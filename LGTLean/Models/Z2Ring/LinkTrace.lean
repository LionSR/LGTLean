/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Ring.LinkControl

/-!
# Traces of the terms on the subspace of the initial state

In the signs of the links, the hopping and gauge terms have trace zero on the subspace `W` of the
initial state `|+⋯+⟩ + |-⋯-⟩`: a hopping term is a double commutator with a gauge term, and the
exchange of the two signs reverses the gauge terms.

For the families `B` and `C` of circuits, in which the hopping or the gauge term is split into its
even and odd parts, the mass term has trace zero as well
(`LGT.Z2Ring.LinkModel.trace_mass_eq_zero`). The reversal of the signs of the odd links maps the
mass term and the odd gauge term to their negatives and keeps the hopping term. It preserves the
subspace, because this contains the states with alternating signs. The two families have the same
subspace.

This determines the Lie algebras of these families in arXiv:2606.05719v1, line 548, where
they are found by computation.
-/

open Module ManyBody ManyBody.RankOneLie

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LGT.Z2Ring.LinkModel

variable {N : ℕ}

/-! ### A criterion for trace zero -/

theorem trace_eq_zero_of_anticomm {V : Type*} [AddCommGroup V] [Module ℂ V] {r y : End ℂ V}
    (h2 : r * r = 1) (h1 : r * y = -(y * r)) : LinearMap.trace ℂ V y = 0 := by
  have h3 : LinearMap.trace ℂ V y = -LinearMap.trace ℂ V y := by
    calc LinearMap.trace ℂ V y = LinearMap.trace ℂ V (r * (r * y)) := by
          rw [← mul_assoc, h2, one_mul]
      _ = -LinearMap.trace ℂ V (r * (y * r)) := by rw [h1, mul_neg, map_neg]
      _ = -LinearMap.trace ℂ V y := by rw [LinearMap.trace_mul_comm, mul_assoc, h2, mul_one]
  have h4 : (2 : ℂ) * LinearMap.trace ℂ V y = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero

/-- An operator that an involution of the invariant subspace maps to its negative has trace
zero. -/
theorem trace_eq_zero_of_conj {W : Submodule ℂ (LinkState N)} {Y R : End ℂ (LinkState N)}
    (hY : ∀ v ∈ W, Y v ∈ W) (hR : ∀ v ∈ W, R v ∈ W) (hRR : ∀ v, R (R v) = v)
    (h : ∀ v, R (Y v) = -Y (R v)) : LinearMap.trace ℂ W (Y.restrict hY) = 0 := by
  have h1 : R.restrict hR * Y.restrict hY = -(Y.restrict hY * R.restrict hR) :=
    LinearMap.ext fun v ↦ Subtype.ext (h v)
  have h2 : R.restrict hR * R.restrict hR = 1 := LinearMap.ext fun v ↦ Subtype.ext (hRR v)
  refine trace_eq_zero_of_anticomm h2 h1

/-! ### Reversal of the signs of a set of links -/

/-- The reversal of the signs of the links in `A`. -/
def reverseConf (A : Finset (Fin N)) (x : Fin N → Bool) : Fin N → Bool := fun n ↦
  if n ∈ A then !x n else x n

/-- The operator that reverses the signs of the links in `A`. -/
def reverse (A : Finset (Fin N)) : End ℂ (LinkState N) :=
  LinearMap.funLeft ℂ ℂ (reverseConf A)

theorem reverse_apply (A : Finset (Fin N)) (f : LinkState N) (x : Fin N → Bool) :
    reverse A f x = f (reverseConf A x) :=
  rfl

theorem reverse_reverse (A : Finset (Fin N)) (f : LinkState N) : reverse A (reverse A f) = f := by
  funext x
  rw [reverse_apply, reverse_apply]
  congr 1
  funext n
  by_cases h : n ∈ A <;> simp [reverseConf, h]

theorem reverseConf_flipAt (A : Finset (Fin N)) (n : Fin N) (x : Fin N → Bool) :
    reverseConf A (flipAt n x) = flipAt n (reverseConf A x) := by
  funext m
  by_cases h : m = n
  · subst h
    by_cases hA : m ∈ A <;> simp [reverseConf, hA, flipAt_same]
  · simp [reverseConf, flipAt_ne h]

theorem complexSign_reverseConf (A : Finset (Fin N)) (x : Fin N → Bool) (n : Fin N) :
    complexSign (reverseConf A x n) = (if n ∈ A then -1 else 1) * complexSign (x n) := by
  by_cases h : n ∈ A <;> simp [reverseConf, h, complexSign_not]

theorem reverse_diag (A : Finset (Fin N)) (h : (Fin N → Bool) → ℂ) (f : LinkState N) :
    reverse A (diag h f) = diag (fun x ↦ h (reverseConf A x)) (reverse A f) :=
  rfl

theorem reverse_single (A : Finset (Fin N)) (x : Fin N → Bool) :
    reverse A (Pi.single x 1) = (Pi.single (reverseConf A x) 1 : LinkState N) := by
  funext y
  rw [reverse_apply, Pi.single_apply, Pi.single_apply]
  refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
  have hr : ∀ z : Fin N → Bool, reverseConf A (reverseConf A z) = z := fun z ↦ by
    funext n
    by_cases h : n ∈ A <;> simp [reverseConf, h]
  exact ⟨fun h ↦ by rw [← h, hr], fun h ↦ by rw [h, hr]⟩

variable [NeZero N]

/-- The reversal of a set of links that contains with `n - 1` also `n + 1` keeps the hopping
terms. -/
theorem reverse_hop {A : Finset (Fin N)} (hA : ∀ n : Fin N, n - 1 ∈ A ↔ n + 1 ∈ A)
    (B : Finset (Fin N)) (f : LinkState N) : reverse A (hopTerm B f) = hopTerm B (reverse A f) := by
  funext x
  rw [reverse_apply, hopTerm, flips_apply, flips_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [reverse_apply, reverseConf_flipAt]
  have h := hA n
  by_cases h1 : n + 1 ∈ A
  · simp [reverseConf, h1, h.2 h1]
  · simp [reverseConf, h1, mt h.1 h1]

omit [NeZero N] in
/-- The exchange of the signs of all links reverses the gauge terms. -/
theorem reverse_univ_gauge (B : Finset (Fin N)) (f : LinkState N) :
    reverse Finset.univ (gaugeTerm B f) = -gaugeTerm B (reverse Finset.univ f) := by
  funext x
  rw [gaugeTerm, reverse_diag, Pi.neg_apply, diag_apply, diag_apply]
  simp [complexSign_reverseConf]

theorem odd_sub_add (hN : Even N) (n : Fin N) : n - 1 ∈ oddSites N ↔ n + 1 ∈ oddSites N := by
  have h1 := odd_add_one hN n
  have h2 := odd_add_one hN (n - 1)
  rw [sub_add_cancel] at h2
  simp only [oddSites, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem reverse_odd_mass (hN : Even N) (f : LinkState N) :
    reverse (oddSites N) (massTerm f) = -massTerm (reverse (oddSites N) f) := by
  funext x
  rw [massTerm, reverse_diag, Pi.neg_apply, diag_apply, diag_apply, ← neg_mul]
  congr 1
  rw [massValue, massValue, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [complexSign_reverseConf, complexSign_reverseConf]
  have h1 := odd_add_one hN n
  simp only [oddSites, Finset.mem_filter, Finset.mem_univ, true_and, h1]
  by_cases h : Odd n.val <;> simp [h]

omit [NeZero N] in
theorem reverse_odd_gauge_odd (f : LinkState N) :
    reverse (oddSites N) (gaugeTerm (oddSites N) f) =
      -gaugeTerm (oddSites N) (reverse (oddSites N) f) := by
  funext x
  rw [gaugeTerm, reverse_diag, Pi.neg_apply, diag_apply, diag_apply, ← neg_mul]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [complexSign_reverseConf, ite_eq_left hn, neg_one_mul]

omit [NeZero N] in
theorem mem_evenSites {n : Fin N} : n ∈ evenSites N ↔ n ∉ oddSites N := by
  simp [evenSites, oddSites]

omit [NeZero N] in
theorem reverse_odd_gauge_even (f : LinkState N) :
    reverse (oddSites N) (gaugeTerm (evenSites N) f) =
      gaugeTerm (evenSites N) (reverse (oddSites N) f) := by
  funext x
  rw [gaugeTerm, reverse_diag, diag_apply, diag_apply]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [complexSign_reverseConf, ite_eq_right (mem_evenSites.1 hn), one_mul]

/-! ### Commutators of the hopping and gauge terms -/

theorem lie_gauge_hop (A B : Finset (Fin N)) (f : LinkState N) (x : Fin N → Bool) :
    ⁅gaugeTerm (N := N) A, hopTerm (N := N) B⁆ f x = ∑ n, if n ∈ B ∧ x (n - 1) = x (n + 1) then
      (if n ∈ A then 2 * complexSign (x n) else 0) * f (flipAt n x) else 0 := by
  rw [gaugeTerm, hopTerm, lie_diag_flips]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h : ∑ m ∈ A, complexSign (x m) - ∑ m ∈ A, complexSign (flipAt n x m) =
      if n ∈ A then 2 * complexSign (x n) else 0 := by
    rw [← Finset.sum_sub_distrib]
    split_ifs with hn
    · rw [Finset.sum_eq_single n (fun m _ hm ↦ by rw [flipAt_ne hm, sub_self])
        (fun h ↦ absurd hn h), flipAt_same, complexSign_not]
      ring
    · exact Finset.sum_eq_zero fun m hm ↦ by
        rw [flipAt_ne (fun h : m = n ↦ hn (h ▸ hm)), sub_self]
  rw [h]

/-- The double commutator with a gauge term selects the hopping terms of its links. -/
theorem lie_lie_gauge_hop (A B : Finset (Fin N)) :
    ⁅gaugeTerm A, ⁅gaugeTerm A, hopTerm B⁆⁆ = (4 : ℂ) • hopTerm (N := N) (A ∩ B) := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  have h1 : ⁅gaugeTerm A, ⁅gaugeTerm (N := N) A, hopTerm (N := N) B⁆⁆ f x =
      (∑ m ∈ A, complexSign (x m)) * ⁅gaugeTerm (N := N) A, hopTerm (N := N) B⁆ f x -
        ⁅gaugeTerm (N := N) A, hopTerm (N := N) B⁆ (gaugeTerm A f) x := rfl
  rw [h1, lie_gauge_hop, lie_gauge_hop, LinearMap.smul_apply, Pi.smul_apply, hopTerm, flips_apply,
    smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [gaugeTerm, diag_apply]
  by_cases hA : n ∈ A
  · have h : ∑ m ∈ A, complexSign (flipAt n x m) = ∑ m ∈ A, complexSign (x m)
      - 2 * complexSign (x n) := by
      rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase A (fun m ↦ complexSign (x m)) hA,
        flipAt_same, complexSign_not,
        Finset.sum_congr rfl fun m hm ↦ by rw [flipAt_ne (Finset.ne_of_mem_erase hm)]]
      ring
    have hs : complexSign (x n) * complexSign (x n) = 1 := by cases x n <;> simp [complexSign]
    rw [h]
    by_cases hB : n ∈ B <;> by_cases h3 : x (n - 1) = x (n + 1) <;> simp [hA, hB, h3]
    linear_combination (4 * f (flipAt n x)) * hs
  · simp [hA]

/-- The gauge terms of `A` commute with the hopping terms of the other links. -/
theorem lie_gauge_hop_of_disjoint {A B : Finset (Fin N)} (h : Disjoint A B) :
    ⁅gaugeTerm A, hopTerm (N := N) B⁆ = (0 : ℂ) • hopTerm (N := N) B := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [lie_gauge_hop, zero_smul]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  by_cases hB : n ∈ B
  · simp [Finset.disjoint_right.1 h hB]
  · simp [hB]

/-- Only the gauge terms of the links of the hopping terms matter for the commutator. -/
theorem lie_gauge_univ_hop (A : Finset (Fin N)) :
    ⁅gaugeTerm (N := N) Finset.univ, hopTerm (N := N) A⁆ =
      ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆ := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  rw [lie_gauge_hop, lie_gauge_hop]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : n ∈ A <;> simp [h]

/-- The parts of the hopping terms of `A` that raise (`c = 1`) and lower (`c = -1`) the gauge
term. -/
def shiftPart (c : ℂ) (A : Finset (Fin N)) : End ℂ (LinkState N) :=
  (1 / 2 : ℂ) • (hopTerm A + (c / 2) • ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆)

theorem lie_gauge_shiftPart {c : ℂ} (hc : c * c = 1) (A : Finset (Fin N)) :
    ⁅gaugeTerm A, shiftPart (N := N) c A⁆ = (2 * c) • shiftPart (N := N) c A := by
  have h := lie_lie_gauge_hop (N := N) A A
  rw [Finset.inter_self] at h
  have e : ⁅gaugeTerm A, shiftPart (N := N) c A⁆ = (1 / 2 : ℂ) • (⁅gaugeTerm A, hopTerm A⁆ +
      (c / 2) • ⁅gaugeTerm (N := N) A, ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆⁆) := by
    simp only [shiftPart, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [e, h, shiftPart]
  have e2 : (2 * c) • (1 / 2 : ℂ) • (hopTerm A +
      (c / 2) • ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆) =
      (1 / 2 : ℂ) • ((c * c) • ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆ +
        (c / 2) • (4 : ℂ) • hopTerm A) := by module
  rw [e2, hc, one_smul]

/-! ### Invariance -/

/-- `W` is mapped into itself by `Y`. -/
abbrev Preserves (W : Submodule ℂ (LinkState N)) (Y : End ℂ (LinkState N)) : Prop :=
  ∀ v ∈ W, Y v ∈ W

omit [NeZero N] in
theorem Preserves.lie {W : Submodule ℂ (LinkState N)} {Y Z : End ℂ (LinkState N)}
    (hY : Preserves W Y) (hZ : Preserves W Z) : Preserves W ⁅Y, Z⁆ := fun v hv ↦ by
  rw [Ring.lie_def]
  exact W.sub_mem (hY _ (hZ v hv)) (hZ _ (hY v hv))

omit [NeZero N] in
theorem Preserves.add {W : Submodule ℂ (LinkState N)} {Y Z : End ℂ (LinkState N)}
    (hY : Preserves W Y) (hZ : Preserves W Z) : Preserves W (Y + Z) := fun v hv ↦
  W.add_mem (hY v hv) (hZ v hv)

omit [NeZero N] in
theorem Preserves.smul {W : Submodule ℂ (LinkState N)} {Y : End ℂ (LinkState N)}
    (hY : Preserves W Y) (c : ℂ) : Preserves W (c • Y) := fun v hv ↦ W.smul_mem c (hY v hv)

/-- A subspace that is preserved by the gauge terms of `A` and the full hopping term is preserved by
the hopping terms of `A`. -/
theorem preserves_hop {W : Submodule ℂ (LinkState N)} {A : Finset (Fin N)}
    (hG : Preserves W (gaugeTerm A)) (hT : Preserves W (hopTerm Finset.univ)) :
    Preserves W (hopTerm A) := by
  have h := ((hG.lie (hG.lie hT)).smul (1 / 4))
  rw [lie_lie_gauge_hop, Finset.inter_univ, smul_smul] at h
  norm_num at h
  exact h

/-! ### The alternating states -/

/-- The configuration with the sign `1` on `S` and `-1` elsewhere. -/
def signsOn (S : Finset (Fin N)) : Fin N → Bool := fun n ↦ decide (n ∈ S)

open scoped ComplexOrder in
/-- If no two links of `A` are neighbours, the state with the sign `1` on `A` and `-1` elsewhere is
reached from the all-minus state. -/
theorem single_signsOn_mem {W : Submodule ℂ (LinkState N)} {A : Finset (Fin N)}
    (hA : ∀ n ∈ A, n - 1 ∉ A ∧ n + 1 ∉ A) (hG : Preserves W (gaugeTerm A))
    (hT : Preserves W (hopTerm A)) (h0 : const false ∈ W) :
    (Pi.single (signsOn A) 1 : LinkState N) ∈ W := by
  set P := shiftPart (N := N) 1 A with hP
  have hPW : Preserves W P := (hT.add ((hG.lie hT).smul _)).smul _
  have hPa : ∀ f x, P f x = ∑ n, if n ∈ A ∧ x (n - 1) = x (n + 1) ∧ x n = true then
      f (flipAt n x) else 0 := by
    intro f x
    change (1 / 2 : ℂ) * (hopTerm A f x +
      (1 / 2 : ℂ) * ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆ f x) = _
    rw [lie_gauge_hop, hopTerm, flips_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h1 : n ∈ A <;> by_cases h2 : x (n - 1) = x (n + 1) <;> cases h3 : x n <;>
      simp [h1, h2, complexSign]; ring
  let w : ℕ → LinkState N := fun k ↦ (P ^ k) (const false)
  have hw : ∀ k, w (k + 1) = P (w k) := fun k ↦ by
    change (P ^ (k + 1)) _ = P ((P ^ k) _)
    rw [pow_succ']
    rfl
  have hwW : ∀ k, w k ∈ W := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [hw]; exact hPW _ ih
  have hnn : ∀ k x, 0 ≤ w k x := by
    intro k
    induction k with
    | zero => exact const_nonneg false
    | succ k ih =>
      intro x
      rw [hw, hPa]
      refine Finset.sum_nonneg fun n _ ↦ ?_
      split_ifs
      · exact ih _
      · exact le_rfl
  have hpos : ∀ k, ∀ S ⊆ A, S.card = k → 0 < w k (signsOn S) := by
    intro k
    induction k with
    | zero =>
      intro S _ hS
      have h1 : signsOn S = fun _ ↦ false := by
        rw [Finset.card_eq_zero.1 hS]
        funext n
        simp [signsOn]
      change 0 < const false (signsOn S)
      rw [h1, const, Pi.single_eq_same]
      exact zero_lt_one
    | succ k ih =>
      intro S hSA hS
      obtain ⟨n, hn⟩ : S.Nonempty := Finset.card_pos.1 (by lia)
      have h1 := hA n (hSA hn)
      have h2 : signsOn S (n - 1) = signsOn S (n + 1) :=
        (decide_eq_false fun h ↦ h1.1 (hSA h)).trans (decide_eq_false fun h ↦ h1.2 (hSA h)).symm
      have h3 : flipAt n (signsOn S) = signsOn (S.erase n) := by
        funext m
        by_cases hm : m = n
        · subst hm; simp [flipAt_same, signsOn, hn]
        · simp [flipAt_ne hm, signsOn, hm]
      rw [hw, hPa]
      refine lt_of_lt_of_le (ih (S.erase n) ((Finset.erase_subset n S).trans hSA)
        (by rw [Finset.card_erase_of_mem hn, hS]; rfl)) ?_
      have h4 := Finset.single_le_sum (f := fun m ↦ if m ∈ A ∧ signsOn S (m - 1) =
        signsOn S (m + 1) ∧ signsOn S m = true then w k (flipAt m (signsOn S)) else 0)
        (fun m _ ↦ by
          split_ifs
          · exact hnn k _
          · exact le_rfl) (Finset.mem_univ n)
      have h5 : signsOn S n = true := by simp [signsOn, hn]
      simpa only [h2, h3, h5, hSA hn, and_self, ite_true] using h4
  -- the vector after `|A|` steps is a multiple of the state
  have he1 : ∀ k : ℕ, gaugeTerm A (w k) = (-A.card + 2 * k : ℂ) • w k := by
    intro k
    induction k with
    | zero =>
      change gaugeTerm A (const false) = _ • const false
      rw [gaugeTerm, diag_const]
      congr 1
      simp [complexSign]
    | succ k ih =>
      rw [hw, shift_eigen (lie_gauge_shiftPart (one_mul 1) A) ih]
      congr 1
      push_cast
      ring
  have he2 : ∀ k : ℕ, gaugeTerm Aᶜ (w k) = (-(Aᶜ).card : ℂ) • w k := by
    intro k
    induction k with
    | zero =>
      change gaugeTerm Aᶜ (const false) = _ • const false
      rw [gaugeTerm, diag_const]
      congr 1
      simp [complexSign]
    | succ k ih =>
      have h1 : ⁅gaugeTerm Aᶜ, P⁆ = (0 : ℂ) • P := by
        have h2 := lie_gauge_hop_of_disjoint (N := N) (disjoint_compl_left (a := A))
        rw [zero_smul] at h2 ⊢
        have h3 : ⁅gaugeTerm (N := N) Aᶜ, gaugeTerm (N := N) A⁆ = 0 :=
          LinearMap.ext fun f ↦ funext fun x ↦ by
            change (_ * (_ * _) - _ * (_ * _) : ℂ) = 0
            ring
        have h4 : ⁅gaugeTerm (N := N) Aᶜ, ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆⁆ = 0 := by
          rw [leibniz_lie, h3, h2]
          simp [Ring.lie_def]
        have h5 : ⁅gaugeTerm Aᶜ, P⁆ = (1 / 2 : ℂ) • (⁅gaugeTerm Aᶜ, hopTerm A⁆ + (1 / 2 : ℂ) •
            ⁅gaugeTerm (N := N) Aᶜ, ⁅gaugeTerm (N := N) A, hopTerm (N := N) A⁆⁆) := by
          simp only [hP, shiftPart, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
          module
        rw [h5, h2, h4]
        simp
      rw [hw, shift_eigen h1 ih, add_zero]
  have hsupp : ∀ x, w A.card x ≠ 0 → x = signsOn A := by
    intro x hx
    have e1 := mul_right_cancel₀ hx (congrFun (he1 A.card) x)
    have e2 := mul_right_cancel₀ hx (congrFun (he2 A.card) x)
    have f1 : ∑ n ∈ A, (1 - complexSign (x n)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linear_combination -e1
    have f2 : ∑ n ∈ Aᶜ, (1 - complexSign (!x n)) = 0 := by
      simp only [complexSign_not, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      linear_combination e2
    have g1 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ one_sub_complexSign_nonneg (x n)).1 f1
    have g2 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ one_sub_complexSign_nonneg (!x n)).1 f2
    funext n
    by_cases hn : n ∈ A
    · have h := g1 n hn
      cases hx' : x n
      · rw [hx'] at h; norm_num [complexSign] at h
      · simp [signsOn, hn]
    · have h := g2 n (Finset.mem_compl.2 hn)
      cases hx' : x n
      · simp [signsOn, hn]
      · rw [hx'] at h; norm_num [complexSign] at h
  have hr := (hpos A.card A subset_rfl rfl).ne'
  have h1 : (Pi.single (signsOn A) 1 : LinkState N) =
      (w A.card (signsOn A))⁻¹ • w A.card := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x = signsOn A
    · rw [hx, Pi.single_eq_same, inv_mul_cancel₀ hr]
    · rw [Pi.single_eq_of_ne hx, not_imp_comm.1 (hsupp x) hx, mul_zero]
  rw [h1]
  exact W.smul_mem _ (hwW _)

/-! ### The families `B` and `C` -/

variable (N) in
/-- The generators of the family `B` in the signs of the links. -/
def linkFamilyB : List (End ℂ (LinkState N)) :=
  [hopTerm (evenSites N), hopTerm (oddSites N), gaugeTerm Finset.univ, massTerm]

variable (N) in
/-- The generators of the family `C` in the signs of the links. -/
def linkFamilyC : List (End ℂ (LinkState N)) :=
  [hopTerm Finset.univ, gaugeTerm (evenSites N), gaugeTerm (oddSites N), massTerm]

theorem hopTerm_add : hopTerm (evenSites N) + hopTerm (oddSites N) = hopTerm Finset.univ := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change hopTerm _ f x + hopTerm _ f x = _
  rw [hopTerm, hopTerm, hopTerm, flips_apply, flips_apply, flips_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : n ∈ oddSites N <;> simp [mem_evenSites, h]

omit [NeZero N] in
theorem gaugeTerm_add :
    gaugeTerm (evenSites N) + gaugeTerm (oddSites N) = gaugeTerm Finset.univ := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change gaugeTerm _ f x + gaugeTerm _ f x = _
  rw [gaugeTerm, gaugeTerm, gaugeTerm, diag_apply, diag_apply, diag_apply, ← add_mul]
  congr 1
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ Odd n.val)
    fun n ↦ complexSign (x n)

/-- The two constant states lie in every subspace that contains the initial state and is preserved
by the gauge term. -/
theorem const_mem {W : Submodule ℂ (LinkState N)} {r : ℂ} (hr : r ≠ 0)
    (hG : Preserves W (gaugeTerm Finset.univ)) (hψ : r • (const true + const false) ∈ W)
    (b : Bool) : const b ∈ W := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h5 := W.smul_mem (r⁻¹ * (1 / 2)) (W.add_mem hψ
    (W.smul_mem (complexSign b * (N : ℂ)⁻¹) (hG _ hψ)))
  convert h5 using 1
  rw [map_smul, map_add, gauge_const_smul, gauge_const_smul]
  funext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  cases b <;> simp only [complexSign, ite_true, Bool.false_eq_true,
      ite_false] <;> field_simp <;> ring

omit [NeZero N] in
theorem lie_diag_diag (h h' : (Fin N → Bool) → ℂ) : ⁅diag h, diag h'⁆ = (0 : ℂ) • diag h' :=
  LinearMap.ext fun f ↦ funext fun x ↦ by
    change (h x * (h' x * f x) - h' x * (h x * f x) : ℂ) = 0 * (h' x * f x)
    ring

omit [NeZero N] in
theorem disjoint_even_odd : Disjoint (evenSites N) (oddSites N) :=
  Finset.disjoint_left.2 fun _ h ↦ mem_evenSites.1 h

/-- **The families `B` and `C` have the same subspace.** -/
theorem circuitSubspace_familyB_eq {r : ℂ} (hr : r ≠ 0) :
    circuitSubspace (linkFamilyB N) (r • (const true + const false)) =
      circuitSubspace (linkFamilyC N) (r • (const true + const false)) := by
  apply le_antisymm
  · -- the family `C` preserves the even and the odd hopping terms
    set W := circuitSubspace (linkFamilyC N) (r • (const true + const false)) with hW
    have hT : Preserves W (hopTerm Finset.univ) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyC])
    have hE : Preserves W (gaugeTerm (evenSites N)) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyC])
    have hO : Preserves W (gaugeTerm (oddSites N)) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyC])
    have hM : Preserves W massTerm := fun _ ↦ map_mem_circuitSubspace (by simp [linkFamilyC])
    refine circuitSubspace_le mem_circuitSubspace_self ?_
    simp only [linkFamilyB, List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl | rfl)
    · exact preserves_hop hE hT
    · exact preserves_hop hO hT
    · rw [← gaugeTerm_add]
      exact hE.add hO
    · exact hM
  · -- the subspace of `B` is spanned by eigenvectors of the even gauge term
    set W := circuitSubspace (linkFamilyB N) (r • (const true + const false)) with hW
    have hE : Preserves W (hopTerm (evenSites N)) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyB])
    have hO : Preserves W (hopTerm (oddSites N)) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyB])
    have hG : Preserves W (gaugeTerm Finset.univ) := fun _ ↦
      map_mem_circuitSubspace (by simp [linkFamilyB])
    have hM : Preserves W massTerm := fun _ ↦ map_mem_circuitSubspace (by simp [linkFamilyB])
    have hψ : r • (const true + const false) ∈ W := mem_circuitSubspace_self
    set G := gaugeTerm (evenSites N) with hGdef
    let U := Submodule.span ℂ {v | v ∈ W ∧ ∃ μ : ℂ, G v = μ • v}
    have hU : ∀ Y : End ℂ (LinkState N), Preserves W Y → (∃ s : ℂ, ⁅G, Y⁆ = s • Y) →
        Preserves U Y := by
      rintro Y hY ⟨s, hs⟩ v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨hx, μ, h⟩ := hx
        exact Submodule.subset_span ⟨hY x hx, μ + s, shift_eigen hs h⟩
      | zero => rw [map_zero]; exact U.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact U.smul_mem c hx
    have hWU : W ≤ U := by
      refine circuitSubspace_le ?_ ?_
      · have hc : ∀ b, const b ∈ U := fun b ↦
          Submodule.subset_span ⟨const_mem hr hG hψ b, _, diag_const _ b⟩
        exact U.smul_mem r (U.add_mem (hc true) (hc false))
      · simp only [linkFamilyB, List.mem_cons, List.not_mem_nil, or_false]
        rintro T (rfl | rfl | rfl | rfl)
        · have hK : Preserves W ⁅G, hopTerm (evenSites N)⁆ := by
            rw [hGdef, ← lie_gauge_univ_hop]
            exact hG.lie hE
          have hs : ∀ c : ℂ, c * c = 1 → Preserves U (shiftPart c (evenSites N)) := fun c hc ↦
            hU _ ((hE.add (hK.smul _)).smul _) ⟨_, lie_gauge_shiftPart hc _⟩
          have h := (hs 1 (one_mul 1)).add (hs (-1) (by ring))
          have e : shiftPart 1 (evenSites N) + shiftPart (-1) (evenSites N) =
              hopTerm (evenSites N) := by
            rw [shiftPart, shiftPart]
            module
          rwa [e] at h
        · exact hU _ hO ⟨0, lie_gauge_hop_of_disjoint disjoint_even_odd⟩
        · exact hU _ hG ⟨0, lie_diag_diag _ _⟩
        · exact hU _ hM ⟨0, lie_diag_diag _ _⟩
    have hGW : Preserves W G := by
      intro v hv
      have h : ∀ v ∈ U, G v ∈ W := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨hx, μ, h⟩ := hx
          rw [h]
          exact W.smul_mem μ hx
        | zero => rw [map_zero]; exact W.zero_mem
        | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
        | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
      exact h v (hWU hv)
    refine circuitSubspace_le hψ ?_
    simp only [linkFamilyC, List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl | rfl)
    · rw [← hopTerm_add]
      exact hE.add hO
    · exact hGW
    · have e : gaugeTerm (oddSites N) = gaugeTerm Finset.univ + (-1 : ℂ) • G := by
        rw [← gaugeTerm_add, hGdef]
        module
      rw [e]
      exact hG.add (hGW.smul _)
    · exact hM

/-- **The mass term has trace zero** on the common subspace of the families `B` and `C`. -/
theorem trace_mass_eq_zero (hN : Even N) {r : ℂ} (hr : r ≠ 0) {W : Submodule ℂ (LinkState N)}
    (hW : W = circuitSubspace (linkFamilyC N) (r • (const true + const false)))
    (hM : Preserves W massTerm) : LinearMap.trace ℂ W (massTerm.restrict hM) = 0 := by
  have hT : Preserves W (hopTerm Finset.univ) := hW ▸ fun _ ↦
    map_mem_circuitSubspace (by simp [linkFamilyC])
  have hE : Preserves W (gaugeTerm (evenSites N)) := hW ▸ fun _ ↦
    map_mem_circuitSubspace (by simp [linkFamilyC])
  have hO : Preserves W (gaugeTerm (oddSites N)) := hW ▸ fun _ ↦
    map_mem_circuitSubspace (by simp [linkFamilyC])
  have hψ : r • (const true + const false) ∈ W := hW ▸ mem_circuitSubspace_self
  have hG : Preserves W (gaugeTerm Finset.univ) := by
    rw [← gaugeTerm_add]
    exact hE.add hO
  have hc := const_mem hr hG hψ false
  -- the alternating states
  have hne : ∀ n : Fin N, (n + 1 ∈ oddSites N ↔ n ∉ oddSites N) := fun n ↦ by
    simpa [oddSites] using odd_add_one hN n
  have h1 : (Pi.single (signsOn (evenSites N)) 1 : LinkState N) ∈ W := by
    refine single_signsOn_mem (fun n hn ↦ ?_) hE (preserves_hop hE hT) hc
    have h := (hne n).2 (mem_evenSites.1 hn)
    exact ⟨fun h' ↦ mem_evenSites.1 h' ((odd_sub_add hN n).2 h), fun h' ↦ mem_evenSites.1 h' h⟩
  have h2 : (Pi.single (signsOn (oddSites N)) 1 : LinkState N) ∈ W := by
    refine single_signsOn_mem (fun n hn ↦ ?_) hO (preserves_hop hO hT) hc
    have h : n + 1 ∉ oddSites N := fun h ↦ (hne n).1 h hn
    exact ⟨fun h' ↦ h ((odd_sub_add hN n).1 h'), h⟩
  have hR : Preserves W (reverse (oddSites N)) := by
    have h : W ≤ W.comap (reverse (oddSites N)) := by
      conv_lhs => rw [hW]
      refine circuitSubspace_le ?_ ?_
      · change reverse (oddSites N) (r • (const true + const false)) ∈ W
        rw [map_smul, map_add, const, const, reverse_single, reverse_single]
        have e1 : reverseConf (oddSites N) (fun _ ↦ true) = signsOn (evenSites N) := by
          funext n
          by_cases h : n ∈ oddSites N <;> simp [reverseConf, signsOn, mem_evenSites, h]
        have e2 : reverseConf (oddSites N) (fun _ ↦ false) = signsOn (oddSites N) := by
          funext n
          by_cases h : n ∈ oddSites N <;> simp [reverseConf, signsOn, h]
        rw [e1, e2]
        exact W.smul_mem r (W.add_mem h1 h2)
      · simp only [linkFamilyC, List.mem_cons, List.not_mem_nil, or_false]
        rintro T (rfl | rfl | rfl | rfl) v hv <;> change reverse (oddSites N) _ ∈ W
        · rw [reverse_hop (odd_sub_add hN)]
          exact hT _ hv
        · rw [reverse_odd_gauge_even]
          exact hE _ hv
        · rw [reverse_odd_gauge_odd]
          exact W.neg_mem (hO _ hv)
        · rw [reverse_odd_mass hN]
          exact W.neg_mem (hM _ hv)
    exact h
  exact trace_eq_zero_of_conj hM hR (reverse_reverse _) (reverse_odd_mass hN)

/-- The hopping terms have trace zero on every subspace that they and the gauge term preserve. -/
theorem trace_hop_eq_zero {W : Submodule ℂ (LinkState N)} {A : Finset (Fin N)}
    (hG : Preserves W (gaugeTerm Finset.univ)) (hT : Preserves W (hopTerm A)) :
    LinearMap.trace ℂ W ((hopTerm A).restrict hT) = 0 := by
  have h := lie_lie_gauge_hop (N := N) Finset.univ A
  rw [Finset.univ_inter] at h
  have h1 : (4 : ℂ) • (hopTerm A).restrict hT =
      (gaugeTerm Finset.univ).restrict hG * (⁅gaugeTerm Finset.univ, hopTerm A⁆).restrict
        (hG.lie hT) - (⁅gaugeTerm Finset.univ, hopTerm A⁆).restrict (hG.lie hT) *
          (gaugeTerm Finset.univ).restrict hG :=
    LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun h v).symm
  have key : ∀ t y z : End ℂ W, (4 : ℂ) • t = y * z - z * y → LinearMap.trace ℂ W t = 0 := by
    intro t y z h2
    have h3 := congrArg (LinearMap.trace ℂ W) h2
    rw [LinearMap.map_smul, LinearMap.map_sub, LinearMap.trace_mul_comm, sub_self] at h3
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  exact key _ _ _ h1

/-- The gauge terms have trace zero on the subspace of the initial state of every circuit whose
generators are terms. -/
theorem trace_gauge_eq_zero {Ts : List (End ℂ (LinkState N))} (hTs : ∀ T ∈ Ts, IsTerm T) {r : ℂ}
    {A : Finset (Fin N)} (hG : Preserves (circuitSubspace Ts (r • (const true + const false)))
      (gaugeTerm A)) :
    LinearMap.trace ℂ _ ((gaugeTerm A).restrict hG) = 0 := by
  set W := circuitSubspace Ts (r • (const true + const false)) with hW
  have hR : Preserves W (reverse Finset.univ) := by
    have h : W ≤ W.comap (reverse Finset.univ) := by
      refine circuitSubspace_le ?_ fun T hT v hv ↦ ?_
      · change reverse Finset.univ (r • (const true + const false)) ∈ W
        rw [map_smul, map_add, const, const, reverse_single, reverse_single]
        have e : ∀ b, reverseConf (Finset.univ : Finset (Fin N)) (fun _ ↦ b) = fun _ ↦ !b :=
          fun b ↦ funext fun n ↦ by simp [reverseConf]
        rw [e, e, add_comm]
        exact mem_circuitSubspace_self
      · change reverse Finset.univ (T v) ∈ W
        have hv' : reverse Finset.univ v ∈ W := hv
        rcases hTs T hT with ⟨B, rfl⟩ | ⟨B, rfl⟩ | rfl
        · rw [reverse_hop (by simp)]
          exact map_mem_circuitSubspace hT hv'
        · rw [reverse_univ_gauge]
          exact W.neg_mem (map_mem_circuitSubspace hT hv')
        · have e : reverse Finset.univ (massTerm v) = massTerm (reverse Finset.univ v) := by
            funext x
            rw [massTerm, reverse_diag, diag_apply, diag_apply]
            simp [massValue, complexSign_reverseConf]
          rw [e]
          exact map_mem_circuitSubspace hT hv'
    exact h
  exact trace_eq_zero_of_conj hG hR (reverse_reverse _) (reverse_univ_gauge A)

end LGT.Z2Ring.LinkModel
