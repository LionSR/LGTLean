/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BareStringQuench
import LGTLean.Models.FiniteGroupFermion.StringQuench
import LGTLean.Models.Schwinger.Defs
import LGTLean.Net.ThermalCluster
import LGTLean.Reduction.PairChain

/-!
# The states of a chain with one colour as states of pairs

On the open chain with a finite gauge group and one colour of staggered fermions the Gauss law fixes
the flux on the links. For static charges at the two ends the states are those of the pairs of
`LGTLean.Reduction.PairChain`: one for every set of vertices with a quark
(`LGT.FiniteGroupFermion.pairState`).

* `LGT.FiniteGroupFermion.hop_forward_pairState`, `LGT.FiniteGroupFermion.hop_backward_pairState` —
  a hop creates or annihilates a pair, with the sign one on an open chain.
* `LGT.FiniteGroupFermion.hamiltonian_mulVec_pairState` — the Hamiltonian on these states.
* `LGT.FiniteGroupFermion.amplitude_pairState` — **the evolution of these states** is that of the
  chain of pairs.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody GaugeSystem Digital FermionFock Colour Schwinger PairChain

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

/-- The character of a representation with one colour. -/
def colourChar {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] [Unique n]
    (D : G →* Matrix n n ℂ) : G →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ D g default default
      map_one' := (congrArg (fun A : Matrix n n ℂ ↦ A default default) (map_one D)).trans
        (one_apply_eq _)
      map_mul' := fun g h ↦ (congrArg (fun A : Matrix n n ℂ ↦ A default default)
        (map_mul D g h)).trans ((Matrix.mul_apply ..).trans (Fintype.sum_unique _)) }

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  [Unique n] {L : ℕ} (D : G →* Matrix n n ℂ) (χ : Fin (L + 1) → G →* ℂˣ)

theorem colourChar_apply (g : G) : (colourChar D g : ℂ) = D g default default := rfl

/-- The gauge system of the chain with one colour. -/
local notation "𝕊" => latticeColourSystem (chain L) D χ

/-- The configurations of the links and the fermions. -/
abbrev ChainConf (G n : Type*) (L : ℕ) := (Fin L → G) × (Fin (L + 1) → Finset n)

/-! ### The action of the operators -/

theorem unit_eq_empty_or_univ (s : Finset n) : s = ∅ ∨ s = univ := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr (eq_univ_iff_forall.2 fun b ↦ Subsingleton.elim a b ▸ h)

theorem matterEmb_mulVec (v : Fin (L + 1)) (K : Module.End ℂ (Finset n →₀ ℂ))
    (f : ChainConf G n L → ℂ) (q : ChainConf G n L) : ((𝕊).matterEmb v K *ᵥ f) q =
      K (Finsupp.single ∅ 1) (q.2 v) * f (q.1, Function.update q.2 v ∅) +
        K (Finsupp.single univ 1) (q.2 v) * f (q.1, Function.update q.2 v univ) := by
  have h1 : ∀ q' : ChainConf G n L, (𝕊).matterEmb v K q q' * f q' =
      (if q' = (q.1, Function.update q.2 v ∅) then
        K (Finsupp.single ∅ 1) (q.2 v) * f q' else 0) +
      if q' = (q.1, Function.update q.2 v univ) then
        K (Finsupp.single univ 1) (q.2 v) * f q' else 0 := fun q' ↦ by
    rw [GroupElement.matrixSystem_matterEmb_apply]
    have h2 : ∀ s : Finset n, q' = (q.1, Function.update q.2 v s) ↔
        (q.1 = q'.1 ∧ ∀ w, w ≠ v → q.2 w = q'.2 w) ∧ q'.2 v = s := fun s ↦ by
      constructor
      · rintro rfl
        exact ⟨⟨rfl, fun w hw ↦ (Function.update_of_ne hw _ _).symm⟩, Function.update_self _ _ _⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine Prod.ext h3.symm (funext fun w ↦ ?_)
        by_cases hw : w = v
        · subst hw; exact h5.trans (Function.update_self (f := q.2) w s).symm
        · exact (h4 w hw).symm.trans (Function.update_of_ne hw s q.2).symm
    simp only [h2]
    by_cases h3 : q.1 = q'.1 ∧ ∀ w, w ≠ v → q.2 w = q'.2 w
    · have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
      rcases unit_eq_empty_or_univ (q'.2 v) with h5 | h5 <;> simp [h3, h5, h6, h6.symm]
    · simp [h3]
  rw [mulVec, dotProduct, sum_congr rfl fun q' _ ↦ h1 q', sum_add_distrib]
  simp

variable (n) in
/-- The sign of the creation operator of the only colour. -/
def oneSign : ℂ := insertSign (default : n) ∅

variable (n) in
theorem oneSign_mul_self : oneSign n * oneSign n = 1 := insertSign_mul_self (notMem_empty _)

theorem annihilation_entry (s t : Finset n) : basisConj n (FermionFock.c default)
    (Finsupp.single t 1) s = if t = univ ∧ s = ∅ then oneSign n else 0 := by
  have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
  rw [basisConj_single, one_smul]
  rcases unit_eq_empty_or_univ t with rfl | rfl
  · rw [c_basis_of_notMem (notMem_empty _)]
    simp [h6]
  · have h1 : (univ : Finset n).erase default = ∅ := by
      ext a
      simp [Subsingleton.elim a default]
    rw [c_basis_of_mem (mem_univ _), h1, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [true_and, eq_comm (a := (∅ : Finset n))]
    rfl

theorem creation_entry (s t : Finset n) : basisConj n (FermionFock.cdag default)
    (Finsupp.single t 1) s = if t = ∅ ∧ s = univ then oneSign n else 0 := by
  rw [basisConj_cdag_single_apply, annihilation_entry, apply_ite star, star_zero, oneSign,
    star_insertSign]
  exact if_congr and_comm rfl rfl

theorem annihilation_mulVec (v : Fin (L + 1)) (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).annihilation v default *ᵥ f) q =
      if q.2 v = ∅ then oneSign n * f (q.1, Function.update q.2 v univ) else 0 := by
  have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
  refine (matterEmb_mulVec D χ v _ f q).trans ?_
  change basisConj n (FermionFock.c default) _ _ * _ +
    basisConj n (FermionFock.c default) _ _ * _ = _
  rw [annihilation_entry, annihilation_entry]
  by_cases h : q.2 v = ∅ <;> simp [h, h6]

theorem creation_mulVec (v : Fin (L + 1)) (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).creation v default *ᵥ f) q =
      if q.2 v = univ then oneSign n * f (q.1, Function.update q.2 v ∅) else 0 := by
  have h6 : (univ : Finset n) ≠ ∅ := univ_nonempty.ne_empty
  refine (matterEmb_mulVec D χ v _ f q).trans ?_
  change basisConj n (FermionFock.cdag default) _ _ * _ +
    basisConj n (FermionFock.cdag default) _ _ * _ = _
  rw [creation_entry, creation_entry]
  by_cases h : q.2 v = univ <;> simp [h, h6]

/-- The sign of the fermions to the left of a vertex. -/
def leftSign (v : Fin (L + 1)) (s : Fin (L + 1) → Finset n) : ℂ :=
  ∏ w with w < v, (-1) ^ #(s w)

theorem jwString_mulVec (v : Fin (L + 1)) (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).jwString (fun _ ↦ parityOp n) v *ᵥ f) q = leftSign v q.2 * f q := by
  rw [GaugeSystem.jwString, GroupElement.matrixSystem_jwStringOn_diagEnd, mulVec_diagonal]
  rfl

theorem leftSign_mul_self (v : Fin (L + 1)) (s : Fin (L + 1) → Finset n) :
    leftSign v s * leftSign v s = 1 := by
  rw [leftSign, ← prod_mul_distrib]
  exact prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num

theorem leftSign_update {v w : Fin (L + 1)} (h : v ≤ w) (s : Fin (L + 1) → Finset n)
    (u : Finset n) : leftSign v (Function.update s w u) = leftSign v s :=
  prod_congr rfl fun x hx ↦ by
    rw [Function.update_of_ne ((mem_filter.1 hx).2.trans_le h).ne]

theorem leftSign_succ (e : Fin L) (s : Fin (L + 1) → Finset n) :
    leftSign e.succ s = (-1) ^ #(s e.castSucc) * leftSign e.castSucc s := by
  have h1 : (univ.filter fun w : Fin (L + 1) ↦ w < e.succ) =
      insert e.castSucc (univ.filter fun w ↦ w < e.castSucc) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [leftSign, h1, prod_insert (by simp)]
  rfl

theorem hopping_eq {x y : Fin (L + 1)} (p : (chain L).Path x y) :
    (𝕊).fermionHopping (fun _ ↦ parityOp n) p =
      (𝕊).jwString (fun _ ↦ parityOp n) x * (𝕊).creation x default *
        ((𝕊).wilsonLine p default default *
          ((𝕊).jwString (fun _ ↦ parityOp n) y * (𝕊).annihilation y default)) := by
  simp only [fermionHopping, dotProduct, mulVec, Fintype.sum_unique]
  rfl

theorem wilsonLine_mulVec (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {x y : Fin (L + 1)}
    (p : (chain L).Path x y) (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).wilsonLine p default default *ᵥ f) q =
      (colourChar D (p.holonomy q.1) : ℂ) * f q := by
  refine (congrArg (fun A : Matrix (ChainConf G n L) (ChainConf G n L) ℂ ↦ (A *ᵥ f) q)
    (wilsonLine_eq_diagonal (isFermionSystem_basisMatter (chain L) hD χ).isGroupElementBasis
      (isFermionSystem_basisMatter (chain L) hD χ).isLinkDiagonal p default default)).trans ?_
  rw [mulVec_diagonal]
  rfl

/-- **The hop to the left along a link.** -/
theorem hop_forward_mulVec (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (e : Fin L)
    (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).fermionHopping (fun _ ↦ parityOp n) (.forward e (.nil _)) *ᵥ f) q =
      if q.2 e.castSucc = univ ∧ q.2 e.succ = ∅ then (colourChar D (q.1 e) : ℂ) *
        f (q.1, Function.update (Function.update q.2 e.castSucc ∅) e.succ univ) else 0 := by
  have hne : e.succ ≠ e.castSucc := Fin.castSucc_lt_succ.ne'
  rw [hopping_eq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine (jwString_mulVec D χ e.castSucc _ q).trans ?_
  rw [creation_mulVec]
  by_cases h1 : q.2 e.castSucc = univ
  swap
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 h.1, mul_zero]
  rw [ite_eq_left h1, wilsonLine_mulVec D χ hD, jwString_mulVec, annihilation_mulVec]
  simp only [Function.update_of_ne hne]
  by_cases h2 : q.2 e.succ = ∅
  swap
  · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 h.2]
    ring
  rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
  have h3 : leftSign ((chain L).dst e) (Function.update q.2 e.castSucc ∅) =
      leftSign e.castSucc q.2 := by
    change leftSign e.succ _ = _
    rw [leftSign_succ, Function.update_self, card_empty, pow_zero, one_mul,
      leftSign_update le_rfl]
  have h4 : (Lattice.Path.forward (Λ := chain L) e (.nil _)).holonomy q.1 = q.1 e := by
    simp [Lattice.Path.holonomy]
  change leftSign e.castSucc q.2 * (oneSign n * ((colourChar D (_ : G) : ℂ) *
    (leftSign ((chain L).dst e) (Function.update q.2 e.castSucc ∅) * (oneSign n * _)))) = _
  rw [h3, h4]
  calc _ = (leftSign e.castSucc q.2 * leftSign e.castSucc q.2) * (oneSign n * oneSign n) *
        ((colourChar D (q.1 e) : ℂ) *
          f (q.1, Function.update (Function.update q.2 e.castSucc ∅) e.succ univ)) := by ring
    _ = _ := by rw [leftSign_mul_self, oneSign_mul_self, one_mul, one_mul]

/-- **The hop to the right along a link.** -/
theorem hop_backward_mulVec (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (e : Fin L)
    (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).fermionHopping (fun _ ↦ parityOp n) (.backward e (.nil _)) *ᵥ f) q =
      if q.2 e.castSucc = ∅ ∧ q.2 e.succ = univ then ((colourChar D (q.1 e) : ℂ)⁻¹) *
        f (q.1, Function.update (Function.update q.2 e.castSucc univ) e.succ ∅) else 0 := by
  have hne : e.succ ≠ e.castSucc := Fin.castSucc_lt_succ.ne'
  rw [hopping_eq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine (jwString_mulVec D χ e.succ _ q).trans ?_
  refine (congrArg (leftSign e.succ q.2 * ·) (creation_mulVec D χ e.succ _ q)).trans ?_
  by_cases h1 : q.2 e.succ = univ
  swap
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 h.2, mul_zero]
  rw [ite_eq_left h1, wilsonLine_mulVec D χ hD]
  refine (congrArg (fun z ↦ leftSign e.succ q.2 * (oneSign n * (_ * z)))
    ((jwString_mulVec D χ e.castSucc _ _).trans
      (congrArg (_ * ·) (annihilation_mulVec D χ e.castSucc _ _)))).trans ?_
  simp only [Function.update_of_ne hne.symm]
  by_cases h2 : q.2 e.castSucc = ∅
  swap
  · rw [ite_eq_right h2, ite_eq_right fun h ↦ h2 h.1]
    ring
  rw [ite_eq_left h2, ite_eq_left ⟨h2, h1⟩, leftSign_succ, h2, card_empty, pow_zero, one_mul,
    leftSign_update Fin.castSucc_lt_succ.le, Function.update_comm hne]
  have h4 : (Lattice.Path.backward (Λ := chain L) e (.nil _)).holonomy q.1 = (q.1 e)⁻¹ := by
    simp [Lattice.Path.holonomy]
  rw [h4, map_inv, Units.val_inv_eq_inv_val]
  calc _ = (leftSign e.castSucc q.2 * leftSign e.castSucc q.2) * (oneSign n * oneSign n) *
        ((colourChar D (q.1 e) : ℂ)⁻¹ *
          f (q.1, Function.update (Function.update q.2 e.castSucc univ) e.succ ∅)) := by ring
    _ = _ := by rw [leftSign_mul_self, oneSign_mul_self, one_mul, one_mul]

/-! ### The states of the pairs -/

variable (n) in
/-- **The fermions of a configuration of quarks**: a quark at a vertex exchanges empty and full. -/
def occupation (d : Fin (L + 1) → Bool) (v : Fin (L + 1)) : Finset n :=
  if decide (v.1 % 2 = 1) = d v then ∅ else univ

omit [LinearOrder n] in
theorem occupation_eq_empty {d : Fin (L + 1) → Bool} {v : Fin (L + 1)} :
    occupation n d v = ∅ ↔ decide (v.1 % 2 = 1) = d v := by
  have h6 : (univ : Finset n) ≠ ∅ := univ_nonempty.ne_empty
  rw [occupation]
  split_ifs with h <;> simp only [h, h6]

omit [LinearOrder n] in
theorem occupation_eq_univ {d : Fin (L + 1) → Bool} {v : Fin (L + 1)} :
    occupation n d v = univ ↔ ¬decide (v.1 % 2 = 1) = d v := by
  have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
  rw [occupation]
  split_ifs with h <;> simp only [h, h6, not_true_eq_false, not_false_eq_true]

omit [LinearOrder n] in
theorem occupation_injective : Function.Injective (occupation n (L := L)) := fun d d' h ↦ by
  funext v
  have h1 := congrArg (· = ∅) (congrFun h v)
  simp only [occupation_eq_empty, eq_iff_iff] at h1
  cases h2 : d v <;> cases h3 : d' v <;> rw [h2, h3] at h1 <;> simp at h1 <;> first | rfl | omega

omit [LinearOrder n] in
theorem fillingDefect_occupation (d : Fin (L + 1) → Bool) (v : Fin (L + 1)) :
    fillingDefect (chainStaggering _) v (occupation n d v) = if d v = true then 1 else 0 := by
  have h1 : (chainStaggering _) v = 1 ↔ v.1 % 2 = 0 := by
    rw [chainStaggering]
    rcases Nat.even_or_odd v.1 with h | h
    · simp [h.neg_one_pow, Nat.even_iff.1 h]
    · simp [h.neg_one_pow, Nat.odd_iff.1 h]
  rw [fillingDefect, occupation]
  rcases Nat.mod_two_eq_zero_or_one v.1 with h | h <;> cases h2 : d v <;> simp [h1, h, h2]

/-- The normalization of the states. -/
def pairNorm (G : Type*) [Fintype G] (L : ℕ) : ℂ := ((√(Fintype.card (Fin L → G)))⁻¹ : ℝ)

/-- **The state of a configuration of quarks**: the fermions of the configuration, and on the link
`e` the flux `c^{q_e - 1}`, where `c` is the character of the fermions and `q_e` the charge to the
left of the link. Without quarks every link carries the flux `c⁻¹`; with a quark at each end of the
chain the links carry no flux. The phases `z_e` remove those of the hopping amplitudes. -/
def pairState (z : Fin L → ℂ) (d : Fin (L + 1) → Bool) : ChainConf G n L → ℂ := fun q ↦
  if q.2 = occupation n d then pairNorm G L * ∏ e : Fin L, (z e ^ charge d e *
    (colourChar D (q.1 e) : ℂ) ^ (charge d e - 1)) else 0

variable {z : Fin L → ℂ}

/-- The states of the pairs are orthonormal. -/
theorem star_pairState_dotProduct (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hz : ∀ e, ‖z e‖ = 1) (d d' : Fin (L + 1) → Bool) :
    star (pairState D z d) ⬝ᵥ pairState D z d' = if d = d' then 1 else 0 := by
  have hc : ∀ g, ‖(colourChar D g : ℂ)‖ = 1 := fun g ↦ by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (hD g)) default) default
    rw [Matrix.mul_apply, Fintype.sum_unique, star_apply, one_apply_eq, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    rw [colourChar_apply]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)
  by_cases h : d = d'
  · subst h
    rw [ite_eq_left rfl, dotProduct, Fintype.sum_prod_type]
    have h1 : ∀ g : Fin L → G, ∑ s, star (pairState D z d) (g, s) * pairState D z d (g, s) =
        ((Fintype.card (Fin L → G) : ℝ)⁻¹ : ℝ) := fun g ↦ by
      rw [sum_eq_single (occupation n d) (fun s _ hs ↦ by
        rw [Pi.star_apply, pairState, ite_eq_right hs, star_zero, zero_mul]) (by simp)]
      rw [Pi.star_apply, pairState, ite_eq_left rfl, Complex.star_def,
        ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, norm_mul, norm_prod,
        prod_eq_one fun e _ ↦ by rw [norm_mul, norm_zpow, norm_zpow, hz, hc, _root_.one_zpow,
          _root_.one_zpow, one_mul], mul_one, pairNorm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity),
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [sum_congr rfl fun g _ ↦ h1 g, sum_const, card_univ, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Complex.ofReal_one]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun q _ ↦ ?_
    rw [Pi.star_apply, pairState, pairState]
    by_cases h1 : q.2 = occupation n d
    · rw [ite_eq_right fun h2 ↦ h (occupation_injective (h1.symm.trans h2)), mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]

omit [LinearOrder n] in
/-- The fermions after a hop. -/
theorem occupation_flip (e : Fin L) (d : Fin (L + 1) → Bool) :
    occupation n (PairChain.flip e d) = Function.update (Function.update (occupation n d) e.castSucc
      (if decide (e.1 % 2 = 1) = d e.castSucc then univ else ∅)) e.succ
        (if decide (e.1 % 2 = 1) = d e.succ then ∅ else univ) := by
  funext v
  by_cases h1 : v = e.succ
  · subst h1
    rw [Function.update_self, occupation, flip_succ, Fin.val_succ]
    rcases Nat.mod_two_eq_zero_or_one e.1 with h | h
    · have h2 : (e.1 + 1) % 2 = 1 := by omega
      cases d e.succ <;> simp [h, h2]
    · have h2 : (e.1 + 1) % 2 = 0 := by omega
      cases d e.succ <;> simp [h, h2]
  rw [Function.update_of_ne h1]
  by_cases h2 : v = e.castSucc
  · subst h2
    rw [Function.update_self, occupation, flip_castSucc, Fin.val_castSucc]
    rcases Nat.mod_two_eq_zero_or_one e.1 with h | h <;> cases d e.castSucc <;> simp [h]
  · have h3 : PairChain.flip e d v = d v := ite_eq_right (by tauto)
    rw [Function.update_of_ne h2, occupation, occupation, h3]

omit [LinearOrder n] in
theorem occupation_link (e : Fin L) (d : Fin (L + 1) → Bool) :
    (occupation n d e.castSucc = if decide (e.1 % 2 = 1) = d e.castSucc then ∅ else univ) ∧
      occupation n d e.succ = if decide (e.1 % 2 = 1) = d e.succ then univ else ∅ := by
  refine ⟨rfl, ?_⟩
  rw [occupation, Fin.val_succ]
  rcases Nat.mod_two_eq_zero_or_one e.1 with h | h
  · have h2 : (e.1 + 1) % 2 = 1 := by omega
    cases d e.succ <;> simp [h, h2]
  · have h2 : (e.1 + 1) % 2 = 0 := by omega
    cases d e.succ <;> simp [h, h2]

omit [Fintype n] [LinearOrder n] [Unique n] in
/-- Two values of a function are exchanged. -/
theorem update_eq_iff {s t : Fin (L + 1) → Finset n} {v w : Fin (L + 1)} (hvw : v ≠ w)
    {a b a' b' : Finset n} : (s v = a' ∧ s w = b' ∧
      Function.update (Function.update s v a) w b = t) ↔
        (t v = a ∧ t w = b ∧ s = Function.update (Function.update t v a') w b') := by
  constructor
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨by rw [Function.update_of_ne hvw, Function.update_self], Function.update_self _ _ _,
      funext fun x ↦ ?_⟩
    by_cases hx : x = w
    · subst hx; rw [Function.update_self, h2]
    · rw [Function.update_of_ne hx]
      by_cases hx' : x = v
      · subst hx'; rw [Function.update_self, h1]
      · rw [Function.update_of_ne hx', Function.update_of_ne hx, Function.update_of_ne hx']
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨by rw [Function.update_of_ne hvw, Function.update_self], Function.update_self _ _ _,
      funext fun x ↦ ?_⟩
    by_cases hx : x = w
    · subst hx; rw [Function.update_self, h2]
    · rw [Function.update_of_ne hx]
      by_cases hx' : x = v
      · subst hx'; rw [Function.update_self, h1]
      · rw [Function.update_of_ne hx', Function.update_of_ne hx, Function.update_of_ne hx']

/-- The change of the phases and the fluxes under a change of the charge at one link. -/
theorem prod_flux {q q' : Fin L → ℤ} {u : Fin L → ℂ} (hu : ∀ e, u e ≠ 0) (hz : ∀ e, z e ≠ 0)
    (e : Fin L) (r : ℤ) (h : ∀ j, q' j = q j + if j = e then r else 0) :
    ∏ j, (z j ^ q' j * u j ^ (q' j - 1)) =
      z e ^ r * u e ^ r * ∏ j, (z j ^ q j * u j ^ (q j - 1)) := by
  rw [← mul_prod_erase _ _ (mem_univ e), ← mul_prod_erase univ (fun j ↦ z j ^ q j * _)
    (mem_univ e)]
  have h1 : ∏ j ∈ univ.erase e, (z j ^ q' j * u j ^ (q' j - 1)) =
      ∏ j ∈ univ.erase e, (z j ^ q j * u j ^ (q j - 1)) := prod_congr rfl fun j hj ↦ by
    rw [h j, ite_eq_right (ne_of_mem_erase hj), add_zero]
  rw [h1, h e, ite_eq_left rfl, zpow_add₀ (hz e), show q e + r - 1 = (q e - 1) + r by ring,
    zpow_add₀ (hu e)]
  ring

/-- **A hop to the left** creates or annihilates a pair, if the charge to the left of the link grows
by one, and vanishes otherwise. -/
theorem hop_forward_pairState (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hz : ∀ e, z e ≠ 0)
    (e : Fin L) (d : Fin (L + 1) → Bool) :
    (𝕊).fermionHopping (fun _ ↦ parityOp n) (.forward e (.nil _)) *ᵥ pairState D z d =
      if d e.castSucc = d e.succ ∧ d e.succ = decide (e.1 % 2 = 1) then
        (z e)⁻¹ • pairState D z (PairChain.flip e d) else 0 := by
  have hne : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
  have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
  funext q
  rw [hop_forward_mulVec D χ hD]
  have h1 := update_eq_iff (s := q.2) (t := occupation n d) hne (a := ∅) (b := univ)
    (a' := univ) (b' := ∅)
  obtain ⟨h2, h3⟩ := occupation_link (n := n) e d
  by_cases h : d e.castSucc = d e.succ ∧ d e.succ = decide (e.1 % 2 = 1)
  · have h4 : decide (e.1 % 2 = 1) = d e.succ := h.2.symm
    have h5 : decide (e.1 % 2 = 1) = d e.castSucc := h4.trans h.1.symm
    rw [ite_eq_left h5] at h2
    rw [ite_eq_left h4] at h3
    have h7 := occupation_flip (n := n) e d
    rw [ite_eq_left h5, ite_eq_left h4] at h7
    rw [ite_eq_left h, Pi.smul_apply, smul_eq_mul]
    simp only [h2, h3, true_and, ← h7] at h1
    by_cases h8 : q.2 = occupation n (PairChain.flip e d)
    · obtain ⟨h9, h10, h11⟩ := h1.2 h8
      rw [ite_eq_left ⟨h9, h10⟩, pairState, pairState, ite_eq_left h11, ite_eq_left h8,
        prod_flux (q := fun j ↦ charge d j) (q' := fun j ↦ charge (PairChain.flip e d) j)
          (u := fun j ↦ (colourChar D (q.1 j) : ℂ)) (fun j ↦ Units.ne_zero _) hz e 1 fun j ↦ by
          rw [charge_flip h.1]
          simp only [Fin.ext_iff]
          split_ifs with h12 h13
          · have h14 : e.1 % 2 = 1 := by simpa [← h5] using h13
            rw [(Nat.odd_iff.2 h14).neg_one_pow]; norm_num
          · have h14 : e.1 % 2 = 0 := by
              have : ¬ e.1 % 2 = 1 := by simpa [← h5] using h13
              omega
            rw [(Nat.even_iff.2 h14).neg_one_pow]
          · rfl, zpow_one, zpow_one]
      have := hz e
      field_simp
    · rw [show pairState D z (PairChain.flip e d) q = 0 from ite_eq_right h8, mul_zero]
      split_ifs with h9
      · rw [pairState, ite_eq_right fun h10 ↦ h8 (h1.1 ⟨h9.1, h9.2, h10⟩), mul_zero]
      · rfl
  · rw [ite_eq_right h, Pi.zero_apply]
    split_ifs with h9
    · rw [pairState, ite_eq_right fun h10 ↦ h ?_, mul_zero]
      obtain ⟨h11, h12, -⟩ := h1.1 ⟨h9.1, h9.2, h10⟩
      rw [h2] at h11
      rw [h3] at h12
      have h13 : decide (e.1 % 2 = 1) = d e.castSucc := by
        by_contra h14; rw [ite_eq_right h14] at h11; exact h6 h11.symm
      have h15 : decide (e.1 % 2 = 1) = d e.succ := by
        by_contra h14; rw [ite_eq_right h14] at h12; exact h6 h12
      exact ⟨h13.symm.trans h15, h15.symm⟩
    · rfl

/-- **A hop to the right** creates or annihilates a pair, if the charge to the left of the link
decreases by one, and vanishes otherwise. -/
theorem hop_backward_pairState (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hz : ∀ e, z e ≠ 0)
    (e : Fin L) (d : Fin (L + 1) → Bool) :
    (𝕊).fermionHopping (fun _ ↦ parityOp n) (.backward e (.nil _)) *ᵥ pairState D z d =
      if d e.castSucc = d e.succ ∧ d e.succ = !decide (e.1 % 2 = 1) then
        z e • pairState D z (PairChain.flip e d) else 0 := by
  have hne : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
  have h6 : (∅ : Finset n) ≠ univ := univ_nonempty.ne_empty.symm
  funext q
  rw [hop_backward_mulVec D χ hD]
  have h1 := update_eq_iff (s := q.2) (t := occupation n d) hne (a := univ) (b := ∅)
    (a' := ∅) (b' := univ)
  obtain ⟨h2, h3⟩ := occupation_link (n := n) e d
  have key : ∀ b : Bool, (¬decide (e.1 % 2 = 1) = b) ↔ b = !decide (e.1 % 2 = 1) := fun b ↦ by
    cases b <;> cases decide (e.1 % 2 = 1) <;> simp
  by_cases h : d e.castSucc = d e.succ ∧ d e.succ = !decide (e.1 % 2 = 1)
  · have h4 : ¬decide (e.1 % 2 = 1) = d e.succ := (key _).2 h.2
    have h5 : ¬decide (e.1 % 2 = 1) = d e.castSucc := by rw [h.1]; exact h4
    rw [ite_eq_right h5] at h2
    rw [ite_eq_right h4] at h3
    have h7 := occupation_flip (n := n) e d
    rw [ite_eq_right h5, ite_eq_right h4] at h7
    rw [ite_eq_left h, Pi.smul_apply, smul_eq_mul]
    simp only [h2, h3, true_and, ← h7] at h1
    by_cases h8 : q.2 = occupation n (PairChain.flip e d)
    · obtain ⟨h9, h10, h11⟩ := h1.2 h8
      rw [ite_eq_left ⟨h9, h10⟩, pairState, pairState, ite_eq_left h11, ite_eq_left h8,
        prod_flux (q := fun j ↦ charge d j) (q' := fun j ↦ charge (PairChain.flip e d) j)
          (u := fun j ↦ (colourChar D (q.1 j) : ℂ)) (fun j ↦ Units.ne_zero _) hz e (-1) fun j ↦ by
          rw [charge_flip h.1]
          simp only [Fin.ext_iff]
          have h15 := h.1.trans h.2
          split_ifs with h12 h13
          · have h14 : e.1 % 2 = 0 := by
              have : ¬ e.1 % 2 = 1 := by simpa [h13] using h15
              omega
            rw [(Nat.even_iff.2 h14).neg_one_pow]
          · have h14 : e.1 % 2 = 1 := by simpa [h13] using h15
            rw [(Nat.odd_iff.2 h14).neg_one_pow]
          · rfl, _root_.zpow_neg_one, _root_.zpow_neg_one]
      have := hz e
      field_simp
    · rw [show pairState D z (PairChain.flip e d) q = 0 from ite_eq_right h8, mul_zero]
      split_ifs with h9
      · rw [pairState, ite_eq_right fun h10 ↦ h8 (h1.1 ⟨h9.1, h9.2, h10⟩), mul_zero]
      · rfl
  · rw [ite_eq_right h, Pi.zero_apply]
    split_ifs with h9
    · rw [pairState, ite_eq_right fun h10 ↦ h ?_, mul_zero]
      obtain ⟨h11, h12, -⟩ := h1.1 ⟨h9.1, h9.2, h10⟩
      rw [h2] at h11
      rw [h3] at h12
      have h13 : ¬decide (e.1 % 2 = 1) = d e.castSucc := fun h14 ↦ by
        rw [ite_eq_left h14] at h11; exact h6 h11
      have h15 : ¬decide (e.1 % 2 = 1) = d e.succ := fun h14 ↦ by
        rw [ite_eq_left h14] at h12; exact h6 h12.symm
      exact ⟨((key _).1 h13).trans ((key _).1 h15).symm, (key _).1 h15⟩
    · rfl

/-! ### The energies -/

/-- The energy of a link with the flux `c^{q - 1}`: zero for the trivial character and `a`
otherwise. -/
def pairFluxEnergy (a : ℝ) (q : ℤ) : ℝ :=
  open Classical in if ∀ g, (colourChar D g : ℂ) ^ (q - 1) = 1 then 0 else a

theorem isFluxEnergy_pairFluxEnergy {a : ℝ} (ha : 0 < a) (hc : ∃ g, colourChar D g ≠ 1) :
    IsFluxEnergy (pairFluxEnergy D a) a where
  zero := by
    obtain ⟨g, hg⟩ := hc
    refine ite_eq_right fun h ↦ hg ?_
    have h1 := h g
    rw [zero_sub, _root_.zpow_neg_one, inv_eq_one] at h1
    exact Units.ext h1
  one := ite_eq_left fun g ↦ by rw [sub_self, zpow_zero]
  nonneg q := by rw [pairFluxEnergy]; split_ifs; exacts [le_rfl, ha.le]
  le q := by rw [pairFluxEnergy]; split_ifs; exacts [ha.le, le_rfl]

omit [Unique n] in
theorem noFlux_mulVec (e : Fin L) (f : ChainConf G n L → ℂ) (q : ChainConf G n L) :
    ((𝕊).linkEmb e (GroupElement.zeroFlux G) *ᵥ f) q =
      (Fintype.card G : ℂ)⁻¹ * ∑ h, f (Function.update q.1 e h, q.2) := by
  have h1 : ∀ q' : ChainConf G n L, (𝕊).linkEmb e (GroupElement.zeroFlux G) q q' * f q' =
      ∑ h, if q' = (Function.update q.1 e h, q.2) then (Fintype.card G : ℂ)⁻¹ * f q' else 0 :=
      fun q' ↦ by
    refine (congrArg (· * f q') (GroupElement.matrixSystem_linkEmb_apply (chain L)
      (fun v ↦ basisMatter D (χ v)) e (GroupElement.zeroFlux G) q q')).trans ?_
    have h2 : ∀ h : G, q' = (Function.update q.1 e h, q.2) ↔
        (q.2 = q'.2 ∧ ∀ w, w ≠ e → q.1 w = q'.1 w) ∧ q'.1 e = h := fun h ↦ by
      constructor
      · rintro rfl
        exact ⟨⟨rfl, fun w hw ↦ (Function.update_of_ne hw _ _).symm⟩, Function.update_self _ _ _⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        refine Prod.ext (funext fun w ↦ ?_) h3.symm
        by_cases hw : w = e
        · subst hw; exact h5.trans (Function.update_self (f := q.1) w h).symm
        · exact (h4 w hw).symm.trans (Function.update_of_ne hw h q.1).symm
    simp only [h2, noFlux_apply]
    by_cases h3 : q.2 = q'.2 ∧ ∀ w, w ≠ e → q.1 w = q'.1 w
    · rw [ite_eq_left h3]
      simp only [and_iff_right h3]
      simp [Finsupp.single_apply]
    · simp [h3]
  rw [mulVec, dotProduct, sum_congr rfl fun q' _ ↦ h1 q', sum_comm, mul_sum]
  exact sum_congr rfl fun h _ ↦ by simp

/-- **The flux of the states of the pairs**: the projection on the state of a link without flux. -/
theorem noFlux_mulVec_pairState (e : Fin L) (d : Fin (L + 1) → Bool) :
    (𝕊).linkEmb e (GroupElement.zeroFlux G) *ᵥ pairState D z d = open Classical in
      if ∀ g, (colourChar D g : ℂ) ^ (charge d e - 1) = 1 then pairState D z d else 0 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext q
  rw [noFlux_mulVec]
  by_cases hq : q.2 = occupation n d
  swap
  · have h2 : ∀ g', pairState D z d (g', q.2) = 0 := fun g' ↦ ite_eq_right hq
    have h3 : pairState D z d q = 0 := ite_eq_right hq
    simp only [h2, sum_const_zero, mul_zero]
    split_ifs <;> simp [h3]
  -- the sum over the group element of the link
  have h2 : ∀ h : G, pairState D z d (Function.update q.1 e h, q.2) =
      (pairNorm G L * z e ^ charge d e * ∏ j ∈ univ.erase e, (z j ^ charge d j *
        (colourChar D (q.1 j) : ℂ) ^ (charge d j - 1))) *
          (colourChar D h : ℂ) ^ (charge d e - 1) := fun h ↦ by
    rw [pairState, ite_eq_left hq, ← mul_prod_erase _ _ (mem_univ e)]
    simp only [Function.update_self]
    rw [prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    ring
  have h3 : pairState D z d q = (pairNorm G L * z e ^ charge d e * ∏ j ∈ univ.erase e,
      (z j ^ charge d j * (colourChar D (q.1 j) : ℂ) ^ (charge d j - 1))) *
          (colourChar D (q.1 e) : ℂ) ^ (charge d e - 1) := by
    rw [← h2, Function.update_eq_self]
  rw [sum_congr rfl fun h _ ↦ h2 h, ← mul_sum]
  split_ifs with h4
  · rw [h3, h4 (q.1 e), sum_congr rfl fun h _ ↦ h4 h, sum_const, card_univ, nsmul_one]
    field_simp
  · rw [Pi.zero_apply]
    let f : G →* ℂ := (Units.coeHom ℂ).comp ((zpowGroupHom (charge d e - 1)).comp (colourChar D))
    have h5 : ∀ h, f h = (colourChar D h : ℂ) ^ (charge d e - 1) := fun h ↦
      Units.val_zpow_eq_zpow_val _ _
    have h6 : ∑ h, f h = 0 := sum_hom_units_eq_zero f fun h7 ↦ h4 fun g ↦ by
      rw [← h5, h7, MonoidHom.one_apply]
    rw [← sum_congr rfl fun h _ ↦ h5 h, h6, mul_zero, mul_zero]

/-- **The electric energy of the states of the pairs.** -/
theorem fluxEnergy_mulVec_pairState (a : ℝ) (e : Fin L) (d : Fin (L + 1) → Bool) :
    (𝕊).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)) *ᵥ pairState D z d =
      (pairFluxEnergy D a (charge d e) : ℂ) • pairState D z d := by
  have h2 : (𝕊).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)) =
      (a : ℂ) • (1 - (𝕊).linkEmb e (GroupElement.zeroFlux G)) := by
    rw [map_smul, map_sub, map_one]
  rw [h2, smul_mulVec, sub_mulVec, one_mulVec,
    noFlux_mulVec_pairState, pairFluxEnergy]
  split_ifs <;> simp

/-- **The number of quarks in the states of the pairs.** -/
theorem number_mulVec_pairState (d : Fin (L + 1) → Bool) :
    (∑ v, (𝕊).excitationNumber (chainStaggering _) (fun _ ↦ numberOp n) (fun _ ↦ Fintype.card n) v)
        *ᵥ
      pairState D z d = (PairChain.number d : ℂ) • pairState D z d := by
  funext q
  rw [sum_congr rfl fun v _ ↦ excitationNumber_eq χ (chainStaggering _) v, sum_mulVec,
      Finset.sum_apply]
  simp only [mulVec_diagonal]
  rw [← sum_mul, Pi.smul_apply, smul_eq_mul]
  by_cases hq : q.2 = occupation n d
  · congr 1
    simp only [hq, fillingDefect_occupation]
    rw [PairChain.number, card_filter]
    push_cast
    rfl
  · rw [show pairState D z d q = 0 from ite_eq_right hq, mul_zero, mul_zero]

/-- **The Hamiltonian on the states of the pairs**: the energy, and the creation and annihilation
of pairs with the amplitudes `-|t_e|`. -/
theorem hamiltonian_mulVec_pairState (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (a M : ℝ)
    {t : Fin L → ℂ} (ht : ∀ e, t e ≠ 0) (d : Fin (L + 1) → Bool) :
    chainQuenchHamiltonian D χ (chainStaggering _) a M t *ᵥ pairState D (fun e ↦ -(t e / ‖t e‖)) d =
      (energy (pairFluxEnergy D a) M d : ℂ) • pairState D (fun e ↦ -(t e / ‖t e‖)) d -
        ∑ e : Fin L, if d e.castSucc = d e.succ then
          (‖t e‖ : ℂ) • pairState D (fun e ↦ -(t e / ‖t e‖)) (PairChain.flip e d) else 0 := by
  set z : Fin L → ℂ := fun e ↦ -(t e / ‖t e‖) with hz
  have hn : ∀ e, (‖t e‖ : ℂ) ≠ 0 := fun e ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ht e))
  have hz0 : ∀ e, z e ≠ 0 := fun e ↦ neg_ne_zero.2 (div_ne_zero (ht e) (hn e))
  have h1 : ∀ e, t e * (z e)⁻¹ = -(‖t e‖ : ℂ) := fun e ↦ by
    have := ht e
    have := hn e
    simp only [hz]
    field_simp
  have h2 : ∀ e, star (t e) * z e = -(‖t e‖ : ℂ) := fun e ↦ by
    have h3 : star (t e) * t e = (‖t e‖ : ℂ) * ‖t e‖ := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    simp only [hz]
    rw [mul_neg, ← mul_div_assoc, h3, mul_div_assoc, div_self (hn e), mul_one]
  -- the two directions of a hop
  have hhop : ∀ e, t e • ((𝕊).fermionHopping (fun _ ↦ parityOp n) (.forward e (.nil _)) *ᵥ
      pairState D z d) + star (t e) • ((𝕊).fermionHopping (fun _ ↦ parityOp n)
        (.backward e (.nil _)) *ᵥ pairState D z d) =
          -(if d e.castSucc = d e.succ then (‖t e‖ : ℂ) • pairState D z (PairChain.flip e d)
            else 0) := fun e ↦ by
    rw [hop_forward_pairState D χ hD hz0, hop_backward_pairState D χ hD hz0]
    by_cases h : d e.castSucc = d e.succ
    · by_cases h3 : d e.succ = decide (e.1 % 2 = 1)
      · have h4 : ¬d e.succ = !decide (e.1 % 2 = 1) := by rw [h3]; simp
        rw [ite_eq_left ⟨h, h3⟩, ite_eq_right fun h5 ↦ h4 h5.2, ite_eq_left h, smul_zero, add_zero,
          smul_smul, h1, neg_smul]
      · have h4 : d e.succ = !decide (e.1 % 2 = 1) := by
          cases h5 : d e.succ <;> cases h6 : decide (e.1 % 2 = 1) <;> simp_all
        rw [ite_eq_right fun h5 ↦ h3 h5.2, ite_eq_left ⟨h, h4⟩, ite_eq_left h, smul_zero, zero_add,
          smul_smul, h2, neg_smul]
    · rw [ite_eq_right fun h5 ↦ h h5.1, ite_eq_right fun h5 ↦ h h5.1, ite_eq_right h, smul_zero,
        smul_zero, add_zero, neg_zero]
  have h3 : (quenchModel (Λ := chain L) (D := D) χ (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G))
      (fun _ ↦ fluxEnergy_mem_invariants D a) (P := Empty) (fun q ↦ q.elim) (fun q ↦ q.elim)
        t).fermionicHamiltonian (fun _ ↦ parityOp n) *ᵥ pairState D z d =
      ∑ e, (𝕊).linkEmb e ((a : ℂ) • (1 - GroupElement.zeroFlux G)) *ᵥ pairState D z d +
        ∑ e, (t e • ((𝕊).fermionHopping (fun _ ↦ parityOp n) (.forward e (.nil _)) *ᵥ
          pairState D z d) + star (t e) • ((𝕊).fermionHopping (fun _ ↦ parityOp n)
            (.backward e (.nil _)) *ᵥ pairState D z d)) := by
    rw [KogutSusskind.fermionicHamiltonian_eq, add_mulVec, sum_mulVec]
    congr 1
    have h4 : ∀ v, (𝕊).matterEmb v ((quenchModel (Λ := chain L) (D := D) χ
        (fun _ ↦ (a : ℂ) • (1 - GroupElement.zeroFlux G)) (fun _ ↦ fluxEnergy_mem_invariants D a) (P
            := Empty)
          (fun q ↦ q.elim) (fun q ↦ q.elim) t).mass v) = 0 := fun v ↦
      map_zero ((𝕊).matterEmb v)
    rw [sum_eq_zero fun v _ ↦ h4 v, univ_eq_empty, sum_empty, zero_add, zero_add,
      Fintype.sum_prod_type, sum_mulVec]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_bool, add_mulVec]
    refine (add_comm _ _).trans ?_
    exact congrArg₂ (· + ·) (smul_mulVec ..) (smul_mulVec ..)
  rw [chainQuenchHamiltonian, quenchHamiltonian, add_mulVec, h3, smul_mulVec,
    number_mulVec_pairState, sum_congr rfl fun e _ ↦ fluxEnergy_mulVec_pairState D χ a e d,
    sum_congr rfl fun e _ ↦ hhop e, sum_neg_distrib, ← sum_smul, energy]
  rw [← sub_eq_add_neg, ← add_sub_assoc]
  congr 1
  push_cast
  rw [add_smul, mul_smul]
  exact add_comm _ _

/-- The states of the pairs as the columns of a matrix. -/
def pairMatrix (z : Fin L → ℂ) : Matrix (ChainConf G n L) (Conf L) ℂ :=
  Matrix.of fun q x ↦ pairState D z x.1 q

/-- **The evolution of the states of the pairs** is that of the chain of pairs. -/
theorem amplitude_pairState (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (a M : ℝ)
    {t : Fin L → ℂ} (ht : ∀ e, t e ≠ 0) (u : ℂ) (x y : Conf L) :
    star (pairState D (fun e ↦ -(t e / ‖t e‖)) y.1) ⬝ᵥ NormedSpace.exp (u •
      chainQuenchHamiltonian D χ (chainStaggering _) a M t) *ᵥ pairState D (fun e ↦ -(t e / ‖t e‖))
          x.1 =
        NormedSpace.exp (u • (ham (pairFluxEnergy D a) (fun e ↦ ‖t e‖) M).map Complex.ofReal)
          y x := by
  set z : Fin L → ℂ := fun e ↦ -(t e / ‖t e‖) with hz
  have hz1 : ∀ e, ‖z e‖ = 1 := fun e ↦ by
    simp only [hz]
    rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ht e))]
  set V := pairMatrix D z with hV
  set h := (ham (pairFluxEnergy D a) (fun e ↦ ‖t e‖) M).map Complex.ofReal with hh
  set H := chainQuenchHamiltonian D χ (chainStaggering _) a M t with hH
  have hcol : ∀ (A : Matrix (ChainConf G n L) (ChainConf G n L) ℂ) q x,
      (A * V) q x = (A *ᵥ pairState D z x.1) q := fun A q x ↦ rfl
  have hint : H * V = V * h := by
    ext q x
    rw [hcol, hH, hamiltonian_mulVec_pairState D χ hD a M ht, Matrix.mul_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have h1 : ∀ y : Conf L, V q y * h y x =
        (if y = x then (energy (pairFluxEnergy D a) M x.1 : ℂ) * pairState D z x.1 q else 0) -
          ∑ e : Fin L, if x.1 e.castSucc = x.1 e.succ ∧ y.1 = PairChain.flip e x.1 then
            (‖t e‖ : ℂ) * pairState D z y.1 q else 0 := fun y ↦ by
      rw [hh, map_apply, ham, of_apply, hopMatrix_symm, hopMatrix]
      push_cast
      rw [mul_sub, mul_sum]
      congr 1
      · by_cases hxy : y = x
        · subst hxy
          simp [hV, pairMatrix, mul_comm]
        · simp [hxy]
      · refine sum_congr rfl fun e _ ↦ ?_
        split_ifs
        · rw [mul_comm]; rfl
        · simp
    rw [sum_congr rfl fun y _ ↦ h1 y, sum_sub_distrib, sum_comm]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [sum_ite_eq' univ x, ite_eq_left (mem_univ x)]
    · refine sum_congr rfl fun e _ ↦ ?_
      by_cases hx : x.1 e.castSucc = x.1 e.succ
      · rw [ite_eq_left hx, sum_eq_single (⟨PairChain.flip e x.1, .step e hx x.2⟩ : Conf L)
          (fun y _ hy ↦ ite_eq_right fun h' ↦ hy (Subtype.ext h'.2)) (by simp),
          ite_eq_left ⟨hx, rfl⟩]
        rfl
      · rw [ite_eq_right hx, sum_eq_zero fun y _ ↦ ite_eq_right fun h' ↦ hx h'.1]
        rfl
  have hexp : NormedSpace.exp (u • H) * V = V * NormedSpace.exp (u • h) :=
    (ClusterExpansion.mul_exp_of_mul_eq (W := V) (A := u • h) (A' := u • H) (by
      rw [Matrix.mul_smul, Matrix.smul_mul, hint])).symm
  have horth : Vᴴ * V = 1 := by
    ext y x
    refine (star_pairState_dotProduct D hD hz1 y.1 x.1).trans ?_
    refine Eq.trans ?_ (Matrix.one_apply (i := y) (j := x)).symm
    exact if_congr ⟨fun h' ↦ Subtype.ext h', fun h' ↦ congrArg _ h'⟩ rfl rfl
  have h2 : (Vᴴ * (NormedSpace.exp (u • H) * V)) y x = NormedSpace.exp (u • h) y x := by
    rw [hexp, ← Matrix.mul_assoc, horth, Matrix.one_mul]
  exact h2

end FiniteGroupFermion

end LGT
