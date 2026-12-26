/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Ring.LinkControl
import LGTLean.Models.Z2Ring.Qubits

/-!
# Controllability of the `ℤ₂` gauge theory on a ring

For the `ℤ₂` gauge theory with staggered matter on a ring of `N` sites, let `H_g = Σ_n X_{n,n+1}`
be the gauge term. The families `A`, `B` and `C` of variational circuits of arXiv:2606.05719v1
have the generators `{H_hop, H_g, H_m}`, `{H_hop^e, H_hop^o, H_g, H_m}` and `{H_hop, H_g^e, H_g^o,
H_m}`, where `e` and `o` denote the sums over even and odd `n`. For every even `N ≥ 2` and each of
them the real Lie algebra of the circuit on the subspace `W` of the initial state contains
`su(W)`: every skew-Hermitian operator of trace zero (`LGT.Z2Ring.mem_circuitLie_familyA`,
`LGT.Z2Ring.mem_circuitLie_familyB`, `LGT.Z2Ring.mem_circuitLie_familyC`).

The source, line 548, finds by computation for `N = 4, …, 12` that the Lie algebra is `u(W)` for
the family `A` and `su(W)` for `B` and `C`, and calls the families maximally expressible. It has
no proof.

**Scope restriction (the trace of the mass term):** which of `u(W)` and `su(W)` occurs depends on
whether the mass term has a nonzero trace on `W`. This is not decided here.

The map `LGT.Z2Ring.linkEmbed` from the functions of the signs of the links to the qubits solves
Gauss's law for the matter and intertwines the terms with those of `LGT.Z2Ring.LinkModel`.
-/

open Matrix ManyBody Module LGT.Z2Ring.LinkModel

noncomputable section

namespace LGT.Z2Ring

variable (N : ℕ)

/-- The gauge terms `X_{n,n+1}` of the links `n ∈ A`; for all links this is `H_g`. Source:
arXiv:2606.05719v1, line 204. -/
def gaugeOn (A : Finset (Fin N)) : End ℂ (State N) :=
  ∑ n ∈ A, pauliX (Sum.inr n)

/-- The even `n`. -/
def evenSites : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ ¬Odd n.val

variable {N}

/-! ### The states with solved Gauss law -/

variable [NeZero N]

/-- The occupation of the site `n` that solves Gauss's law `X_{n-1,n} Z_n X_{n,n+1} = (-1)^n` for
the signs `x` of the links. -/
def matterBit (x : Fin N → Bool) (n : Fin N) : Bool :=
  (x (n - 1) == x n) == decide (Odd n.val)

omit [NeZero N] in
/-- The amplitude of the product of eigenvectors of `X` on the links. -/
def linkFactor (x : Fin N → Bool) (s : Qubit N → Bool) : ℂ :=
  ∏ n : Fin N, ((√2 : ℂ)⁻¹ * if s (Sum.inr n) then sgn (x n) else 1)

/-- The state with the signs `x` of the links. -/
def linkKet (x : Fin N → Bool) : State N := fun s ↦
  if ∀ n, s (Sum.inl n) = matterBit x n then linkFactor x s else 0

/-- The map from functions of the signs of the links to the qubits. -/
def linkEmbed : LinkState N →ₗ[ℂ] State N where
  toFun f := ∑ x, f x • linkKet x
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [mul_smul, Finset.smul_sum]

theorem linkEmbed_apply (f : LinkState N) : linkEmbed f = ∑ x, f x • linkKet x :=
  rfl

theorem linkEmbed_single (x : Fin N → Bool) :
    linkEmbed (Pi.single x 1 : LinkState N) = linkKet x := by
  rw [linkEmbed_apply, Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
  simp

/-! ### The gauge term -/

theorem pauliX_linkKet (n : Fin N) (x : Fin N → Bool) :
    pauliX (Sum.inr n) (linkKet x) = sgn (x n) • linkKet x := by
  funext s
  change linkKet x (flip (Sum.inr n) s) = sgn (x n) * linkKet x s
  have h1 : ∀ m, flip (Sum.inr n) s (Sum.inl m) = s (Sum.inl m) := fun m ↦ by simp [flip]
  have h2 : linkFactor x (flip (Sum.inr n) s) = sgn (x n) * linkFactor x s := by
    rw [linkFactor, linkFactor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ n),
      ← Finset.mul_prod_erase Finset.univ (fun m ↦ ((√2 : ℂ)⁻¹ * if s (Sum.inr m) then sgn (x m)
        else 1)) (Finset.mem_univ n)]
    have h3 : ∀ m ∈ Finset.univ.erase n, ((√2 : ℂ)⁻¹ * if flip (Sum.inr n) s (Sum.inr m) then
        sgn (x m) else 1) = (√2 : ℂ)⁻¹ * if s (Sum.inr m) then sgn (x m) else 1 := by
      intro m hm
      simp [flip, Finset.ne_of_mem_erase hm]
    rw [Finset.prod_congr rfl h3]
    have h4 : flip (Sum.inr n) s (Sum.inr n) = !s (Sum.inr n) := by simp [flip]
    rw [h4]
    cases s (Sum.inr n) <;> cases x n <;> simp [sgn]
  simp only [linkKet, h1, h2]
  split_ifs <;> simp

theorem gaugeOn_linkEmbed (A : Finset (Fin N)) (f : LinkState N) :
    linkEmbed (gaugeTerm A f) = gaugeOn N A (linkEmbed f) := by
  rw [linkEmbed_apply, linkEmbed_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, gaugeOn, LinearMap.sum_apply]
  simp only [pauliX_linkKet]
  rw [← Finset.sum_smul, gaugeTerm, LinkModel.diag_apply, mul_comm, mul_smul]

/-! ### The mass term -/

theorem matterBit_sign (x : Fin N → Bool) (n : Fin N) :
    (-1 : ℂ) ^ n.val * (if matterBit x n then -1 else 1) = sgn (x (n - 1)) * sgn (x n) := by
  by_cases h : Odd n.val
  · rw [h.neg_one_pow]
    cases h1 : x (n - 1) <;> cases h2 : x n <;> simp [matterBit, h, h1, h2, sgn]
  · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow]
    cases h1 : x (n - 1) <;> cases h2 : x n <;> simp [matterBit, h, h1, h2, sgn]

theorem mass_linkEmbed (f : LinkState N) : linkEmbed (massTerm f) = mass N (linkEmbed f) := by
  rw [linkEmbed_apply, linkEmbed_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h : mass N (linkKet x) = massValue x • linkKet x := by
    funext s
    rw [mass, LinearMap.sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hs : ∀ n, s (Sum.inl n) = matterBit x n
    · have h1 : massValue x =
          ∑ n : Fin N, (-1 : ℂ) ^ n.val * (if s (Sum.inl n) then -1 else 1) := by
        rw [massValue, ← Equiv.sum_comp (Equiv.addRight (1 : Fin N))
          fun n : Fin N ↦ (-1 : ℂ) ^ n.val * (if s (Sum.inl n) then -1 else 1)]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hs, matterBit_sign]
        simp
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change (-1 : ℂ) ^ n.val * ((if s (Sum.inl n) then -1 else 1) * linkKet x s) = _
      rw [mul_assoc]
    · have h1 : linkKet x s = 0 := ite_eq_right hs
      rw [h1, mul_zero]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      change (-1 : ℂ) ^ n.val * ((if s (Sum.inl n) then -1 else 1) * linkKet x s) = 0
      rw [h1, mul_zero, mul_zero]
  rw [map_smul, h, massTerm, LinkModel.diag_apply, mul_comm, mul_smul]

/-! ### The hopping term -/

theorem matterBit_flipAt (h2 : 2 ≤ N) (n m : Fin N) (x : Fin N → Bool) :
    matterBit (flipAt n x) m = if m = n ∨ m = n + 1 then !matterBit x m else matterBit x m := by
  have hn := val_ne_add_one h2 n
  by_cases h1 : m = n
  · subst h1
    rw [matterBit, matterBit, flipAt_same, flipAt_ne (sub_one_ne h2 m)]
    cases x (m - 1) <;> cases x m <;> cases decide (Odd m.val) <;> simp
  · by_cases h3 : m = n + 1
    · subst h3
      rw [matterBit, matterBit, add_sub_cancel_right, flipAt_same, flipAt_ne hn.symm]
      cases x n <;> cases x (n + 1) <;> cases decide (Odd (n + 1).val) <;> simp
    · have h4 : m - 1 ≠ n := fun h ↦ h3 (sub_eq_iff_eq_add.1 h)
      rw [matterBit, matterBit, flipAt_ne h1, flipAt_ne h4]
      simp [h1, h3]

theorem matterBit_eq_iff (hN : Even N) (n : Fin N) (x : Fin N → Bool) :
    matterBit x n = matterBit x (n + 1) ↔ x (n - 1) ≠ x (n + 1) := by
  have h := odd_add_one hN n
  rw [matterBit, matterBit, add_sub_cancel_right]
  by_cases h1 : Odd n.val <;> simp only [h, h1, not_true, not_false_iff, decide_true,
    decide_false] <;> cases x (n - 1) <;> cases x n <;> cases x (n + 1) <;> simp

omit [NeZero N] in
theorem linkFactor_flipAt (n : Fin N) (x : Fin N → Bool) (s : Qubit N → Bool) :
    linkFactor (flipAt n x) s = (if s (Sum.inr n) then -1 else 1) * linkFactor x s := by
  rw [linkFactor, linkFactor, ← Finset.mul_prod_erase _ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase Finset.univ (fun m ↦ ((√2 : ℂ)⁻¹ * if s (Sum.inr m) then sgn (x m)
      else 1)) (Finset.mem_univ n), flipAt_same,
    Finset.prod_congr rfl fun m hm ↦ by rw [flipAt_ne (Finset.ne_of_mem_erase hm)], sgn_not]
  split_ifs <;> ring

theorem hopOn_linkKet (hN : Even N) (h2 : 2 ≤ N) (A : Finset (Fin N)) (x : Fin N → Bool) :
    hopOn N A (linkKet x) =
      ∑ n ∈ A, if x (n - 1) = x (n + 1) then linkKet (flipAt n x) else 0 := by
  funext s
  rw [hopOn_apply h2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn := val_ne_add_one h2 n
  set s' := flip (Sum.inl (n + 1)) (flip (Sum.inl n) s) with hs'
  have hs1 : ∀ m, s' (Sum.inl m) = if m = n ∨ m = n + 1 then !s (Sum.inl m) else s (Sum.inl m) := by
    intro m
    by_cases h1 : m = n
    · subst h1; simp [hs', flip, Function.update_apply, hn]
    · by_cases h3 : m = n + 1
      · subst h3; simp [hs', flip, hn.symm]
      · simp [hs', flip, Function.update_apply, h1, h3]
  have hs3 : linkFactor x s' = linkFactor x s := by
    simp [linkFactor, hs', flip, Function.update_apply]
  have hiff : (∀ m, s' (Sum.inl m) = matterBit x m) ↔
      ∀ m, s (Sum.inl m) = matterBit (flipAt n x) m := by
    refine forall_congr' fun m ↦ ?_
    rw [hs1, matterBit_flipAt h2]
    split_ifs
    · cases s (Sum.inl m) <;> cases matterBit x m <;> simp
    · rfl
  by_cases h : ∀ m, s (Sum.inl m) = matterBit (flipAt n x) m
  · have e1 : linkKet x s' = linkFactor x s := by
      rw [linkKet, ite_eq_left (hiff.2 h), hs3]
    have e2 : linkKet (flipAt n x) s = (if s (Sum.inr n) then -1 else 1) * linkFactor x s := by
      rw [linkKet, ite_eq_left h, linkFactor_flipAt]
    have e3 : s (Sum.inl n) = s (Sum.inl (n + 1)) ↔ ¬x (n - 1) = x (n + 1) := by
      rw [h, h, matterBit_eq_iff hN, flipAt_ne (sub_one_ne h2 n), flipAt_ne hn.symm]
    by_cases h5 : x (n - 1) = x (n + 1)
    · rw [ite_eq_right fun h6 ↦ e3.1 h6 h5, ite_eq_left h5, e1, e2]
    · rw [ite_eq_left (e3.2 h5), ite_eq_right h5]
      rfl
  · have e1 : linkKet x s' = 0 := ite_eq_right (mt hiff.1 h)
    have e2 : linkKet (flipAt n x) s = 0 := ite_eq_right h
    rw [e1, mul_zero, ite_self]
    split_ifs
    · exact e2.symm
    · rfl

theorem hopOn_linkEmbed (hN : Even N) (h2 : 2 ≤ N) (A : Finset (Fin N)) (f : LinkState N) :
    linkEmbed (hopTerm A f) = hopOn N A (linkEmbed f) := by
  rw [linkEmbed_apply, linkEmbed_apply, map_sum]
  simp only [map_smul, hopOn_linkKet hN h2, hopTerm, flips_apply, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := A), ← Finset.sum_subset
    (Finset.subset_univ A) fun n _ hn ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hn]]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  refine Finset.sum_nbij' (flipAt n) (flipAt n) (by simp) (by simp)
    (fun x _ ↦ flipAt_flipAt n x) (fun x _ ↦ flipAt_flipAt n x) fun x _ ↦ ?_
  rw [flipAt_ne (sub_one_ne h2 n), flipAt_ne (val_ne_add_one h2 n).symm, flipAt_flipAt]
  by_cases h : x (n - 1) = x (n + 1) <;> simp [h, hn]

/-! ### The scalar product and the initial state -/

omit [NeZero N] in
theorem dot_pauliX (q : Qubit N) (f g : State N) :
    dot _ (pauliX q f) g = dot _ f (pauliX q g) := by
  have hf : ∀ s : Qubit N → Bool, flip q (flip q s) = s := fun s ↦ by simp [flip]
  rw [dot_apply, dot_apply]
  refine Finset.sum_nbij' (flip q) (flip q) (by simp) (by simp) (fun s _ ↦ hf s)
    (fun s _ ↦ hf s) fun s _ ↦ ?_
  change star (f (flip q s)) * g s = star (f (flip q s)) * g (flip q (flip q s))
  rw [hf]

theorem dot_linkKet (x y : Fin N → Bool) :
    dot _ (linkKet x) (linkKet y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl, dot_apply]
    have h1 : ∀ s : Qubit N → Bool, star (linkKet x s) * linkKet x s =
        if (fun n ↦ s (Sum.inl n)) = matterBit x then (2 : ℂ)⁻¹ ^ N else 0 := by
      intro s
      rw [linkKet]
      simp only [funext_iff]
      split_ifs with hs
      · rw [linkFactor, star_prod, ← Finset.prod_mul_distrib]
        have h3 : (√2 : ℂ) * √2 = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        have h4 : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by rw [← mul_inv, h3]
        have h5 : star ((√2 : ℂ)⁻¹) = (√2 : ℂ)⁻¹ := by simp
        have h6 : ∀ n, star ((√2 : ℂ)⁻¹ * if s (Sum.inr n) then sgn (x n) else 1) *
            ((√2 : ℂ)⁻¹ * if s (Sum.inr n) then sgn (x n) else 1) = 2⁻¹ := fun n ↦ by
          rw [star_mul', h5]
          cases s (Sum.inr n) <;> cases x n <;> simp [sgn, h4]
        simp only [h6, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · simp
    simp only [h1]
    rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) Bool).symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp [Equiv.sumArrowEquivProdArrow, Finset.sum_ite_eq']
  · rw [ite_eq_right h]
    obtain ⟨n, hn⟩ := Function.ne_iff.1 h
    have h1 := dot_pauliX (Sum.inr n) (linkKet x) (linkKet y)
    rw [pauliX_linkKet, pauliX_linkKet, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul, starRingEnd_apply, star_sgn] at h1
    have h3 : (sgn (x n) - sgn (y n)) * dot _ (linkKet x) (linkKet y) = 0 := by
      linear_combination h1
    refine (mul_eq_zero.1 h3).resolve_left ?_
    cases h4 : x n <;> cases h5 : y n <;> simp [h4, h5, sgn] at hn ⊢; norm_num

theorem dot_linkEmbed (f g : LinkState N) :
    dot _ (linkEmbed f) (linkEmbed g) = dot _ f g := by
  rw [linkEmbed_apply, linkEmbed_apply, dot_apply (X := Fin N → Bool)]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul,
    dot_linkKet, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [mul_comm]

theorem linkEmbed_injective : Function.Injective (linkEmbed (N := N)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine eq_zero_of_dot_self ?_
  rw [← dot_linkEmbed, hf, map_zero]

theorem linkEmbed_initial :
    linkEmbed ((√2 : ℂ)⁻¹ • (const true + const false) : LinkState N) = initial N := by
  rw [map_smul, map_add, const, const, linkEmbed_single, linkEmbed_single]
  funext s
  rw [initial, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  congr 1
  have h1 : ∀ b, matterBit (fun _ : Fin N ↦ b) = fun n ↦ decide (Odd n.val) := fun b ↦
    funext fun n ↦ by simp [matterBit]
  simp only [linkKet, h1]
  by_cases h : ∀ n : Fin N, s (Sum.inl n) = decide (Odd n.val)
  · rw [ite_eq_left h, ite_eq_left h, Finset.prod_eq_one fun n _ ↦ ite_eq_left (h n), one_mul]
    simp [linkFactor, sgn]
  · obtain ⟨n, hn⟩ := not_forall.1 h
    rw [ite_eq_right h, ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ n) (ite_eq_right hn)]
    simp

/-! ### The families of circuits -/

/-- **Controllability for terms on sets of bonds and links**: the general statement for the
families of circuits below. The generators `Ts'` of the circuit are the images of terms `Ts` in
the signs of the links. -/
theorem mem_circuitLie_of_terms (hN : Even N) (h2 : 2 ≤ N) {Ts : List (End ℂ (LinkState N))}
    {Ts' : List (End ℂ (State N))}
    (hTT : List.Forall₂ (fun T T' ↦ ∀ v, linkEmbed (T v) = T' (linkEmbed v)) Ts Ts')
    (hTs : ∀ T ∈ Ts, IsTerm T) (hT : hopTerm Finset.univ ∈ Submodule.span ℂ {T | T ∈ Ts})
    (hG : gaugeTerm Finset.univ ∈ Submodule.span ℂ {T | T ∈ Ts})
    (hM : massTerm ∈ Submodule.span ℂ {T | T ∈ Ts})
    {X : End ℂ (circuitSubspace Ts' (initial N))} (hX : IsSkew (dot _) X)
    (htr : LinearMap.trace ℂ _ X = 0) : X ∈ circuitLie Ts' (initial N) := by
  revert X
  rw [← linkEmbed_initial]
  intro X hX htr
  obtain ⟨E, hE⟩ := exists_equiv_circuitSubspace linkEmbed linkEmbed_injective hTT
    ((√2 : ℂ)⁻¹ • (const true + const false) : LinkState N)
  refine mem_circuitLie_of_conj (fun T hT0 ↦ ?_) E hE ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hT0
    exact ⟨Ts'[i]'(by rw [← hTT.length_eq]; exact hi), List.getElem_mem _, hTT.get hi _⟩
  · refine LinkModel.mem_circuitLie hN h2 hTs hT hG hM (by simp) (fun v w ↦ ?_) ?_
    · have h1 := hX (E v) (E w)
      have h3 : ∀ a : circuitSubspace Ts' _, linkEmbed (E.symm a : LinkState N) = a := fun a ↦ by
        rw [← hE, E.apply_symm_apply]
      rw [← dot_linkEmbed, ← dot_linkEmbed]
      change dot _ (linkEmbed (E.symm (X (E v)) : LinkState N)) (linkEmbed (w : LinkState N)) =
        -dot _ (linkEmbed (v : LinkState N)) (linkEmbed (E.symm (X (E w)) : LinkState N))
      rw [h3, h3, ← hE, ← hE]
      exact h1
    · have h1 := LinearMap.trace_conj' X E.symm
      rw [LinearEquiv.conj_apply] at h1
      exact h1.trans htr

theorem hopTerm_add : hopTerm (evenSites N) + hopTerm (oddSites N) = hopTerm Finset.univ := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change hopTerm _ f x + hopTerm _ f x = _
  rw [hopTerm, hopTerm, hopTerm, flips_apply, flips_apply, flips_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : n ∈ oddSites N
  · have h' : n ∉ evenSites N := fun h1 ↦ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h).2
    simp [h, h']
  · have h' : n ∈ evenSites N := Finset.mem_filter.2 ⟨Finset.mem_univ n, fun h1 ↦
      h (Finset.mem_filter.2 ⟨Finset.mem_univ n, h1⟩)⟩
    simp [h, h']

omit [NeZero N] in
theorem gaugeTerm_add :
    gaugeTerm (evenSites N) + gaugeTerm (oddSites N) = gaugeTerm Finset.univ := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  change gaugeTerm _ f x + gaugeTerm _ f x = _
  rw [gaugeTerm, gaugeTerm, gaugeTerm, LinkModel.diag_apply, LinkModel.diag_apply,
    LinkModel.diag_apply, ← add_mul]
  congr 1
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ Odd n.val)
    fun n ↦ sgn (x n)

variable (N)

/-- The generators `H_hop, H_g, H_m` of the family `A`. Source: arXiv:2606.05719v1, line 359. -/
def familyA : List (End ℂ (State N)) :=
  [hop N, gaugeOn N Finset.univ, mass N]

/-- The generators `H_hop^e, H_hop^o, H_g, H_m` of the family `B`. Source: arXiv:2606.05719v1,
line 360. -/
def familyB : List (End ℂ (State N)) :=
  [hopOn N (evenSites N), hopOn N (oddSites N), gaugeOn N Finset.univ, mass N]

/-- The generators `H_hop, H_g^e, H_g^o, H_m` of the family `C`. Source: arXiv:2606.05719v1,
line 361. -/
def familyC : List (End ℂ (State N)) :=
  [hop N, gaugeOn N (evenSites N), gaugeOn N (oddSites N), mass N]

variable {N}

/-- **The family `A` contains `su(W)`.** On the subspace of the initial state every skew-Hermitian
operator of trace zero lies in the real Lie algebra of the circuit, for every even `N ≥ 2`. -/
theorem mem_circuitLie_familyA (hN : Even N) (h2 : 2 ≤ N)
    {X : End ℂ (circuitSubspace (familyA N) (initial N))} (hX : IsSkew (dot _) X)
    (htr : LinearMap.trace ℂ _ X = 0) : X ∈ circuitLie (familyA N) (initial N) := by
  refine mem_circuitLie_of_terms hN h2
    (Ts := [hopTerm Finset.univ, gaugeTerm Finset.univ, massTerm]) ?_ ?_ ?_ ?_ ?_ hX htr
  · exact .cons (hopOn_linkEmbed hN h2 _) (.cons (gaugeOn_linkEmbed _) (.cons mass_linkEmbed .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  all_goals exact Submodule.subset_span (by simp)

/-- **The family `B` contains `su(W)`.** On the subspace of the initial state every skew-Hermitian
operator of trace zero lies in the real Lie algebra of the circuit, for every even `N ≥ 2`. -/
theorem mem_circuitLie_familyB (hN : Even N) (h2 : 2 ≤ N)
    {X : End ℂ (circuitSubspace (familyB N) (initial N))} (hX : IsSkew (dot _) X)
    (htr : LinearMap.trace ℂ _ X = 0) : X ∈ circuitLie (familyB N) (initial N) := by
  refine mem_circuitLie_of_terms hN h2 (Ts := [hopTerm (evenSites N), hopTerm (oddSites N),
    gaugeTerm Finset.univ, massTerm]) ?_ ?_ ?_ ?_ ?_ hX htr
  · exact .cons (hopOn_linkEmbed hN h2 _) (.cons (hopOn_linkEmbed hN h2 _)
      (.cons (gaugeOn_linkEmbed _) (.cons mass_linkEmbed .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rw [← hopTerm_add]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  all_goals exact Submodule.subset_span (by simp)

/-- **The family `C` contains `su(W)`.** On the subspace of the initial state every skew-Hermitian
operator of trace zero lies in the real Lie algebra of the circuit, for every even `N ≥ 2`. -/
theorem mem_circuitLie_familyC (hN : Even N) (h2 : 2 ≤ N)
    {X : End ℂ (circuitSubspace (familyC N) (initial N))} (hX : IsSkew (dot _) X)
    (htr : LinearMap.trace ℂ _ X = 0) : X ∈ circuitLie (familyC N) (initial N) := by
  refine mem_circuitLie_of_terms hN h2 (Ts := [hopTerm Finset.univ, gaugeTerm (evenSites N),
    gaugeTerm (oddSites N), massTerm]) ?_ ?_ ?_ ?_ ?_ hX htr
  · exact .cons (hopOn_linkEmbed hN h2 _) (.cons (gaugeOn_linkEmbed _)
      (.cons (gaugeOn_linkEmbed _) (.cons mass_linkEmbed .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro T (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · exact Submodule.subset_span (by simp)
  · rw [← gaugeTerm_add]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)

end LGT.Z2Ring
