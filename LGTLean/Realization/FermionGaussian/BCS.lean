/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.GaussianState

/-!
# States of BCS type

Let `ψ†_k = Σ_x U_{kx} c†_x` be the creation operators of an orthonormal family of modes, given by
the rows of a matrix `U` with `U U† = 1`, and let `k ↦ k̄` be an involution of the labels, such as
the reversal of the momentum. For a set `S` containing at most one label of each pair `{k, k̄}`, and
no label with `k̄ = k`, and for a vector `x₀` the state of BCS type is

`∏_{k ∈ S} (α_k + β_k ψ†_k ψ†_{k̄}) x₀`

(`LGT.FermionFock.bcsState`). If `ψ_k x₀ = 0` for the labels of all pairs, then

* it satisfies `α_k ψ_k = β_k ψ†_{k̄}` and `α_k ψ_{k̄} = -β_k ψ†_k`
  (`LGT.FermionFock.smul_modeC_bcsState`, `LGT.FermionFock.smul_modeC_bcsState'`);
* its squared norm is `∏_{k ∈ S} (|α_k|² + |β_k|²) ‖x₀‖²` (`LGT.FermionFock.fockInner_bcsState`);
* the mode `k ∈ S` has the occupation number `|β_k|² / (|α_k|² + |β_k|²)` and the pairing amplitude
  `⟨ψ_{k̄} ψ_k⟩ = ᾱ_k β_k / (|α_k|² + |β_k|²)`, and both are the same for `k̄` up to the sign of the
  second (`LGT.FermionFock.expect_number_bcsState`, `LGT.FermionFock.expect_pair_bcsState`).

Conversely the annihilators determine the state. If the family of modes is complete, a nonzero
vector that satisfies these equations with `(α_k, β_k) ≠ 0`, and for which every mode with `k̄ = k`
is empty or filled, is a multiple of the state of BCS type whose vector `x₀` has the filled modes
occupied (`LGT.FermionFock.exists_eq_smul_bcsState`). The amplitudes `α_k` may vanish: then the
pair `{k, k̄}` is occupied.

Two nonzero states of BCS type with the same modes are proportional if and only if
`α_k β'_k = α'_k β_k` for all pairs (`LGT.FermionFock.exists_bcsState_eq_smul`,
`LGT.FermionFock.mul_eq_mul_of_bcsState_eq_smul`).

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 905–1000 (`BCSnormd`,
`BCSnnormd`, `BCSfuncs0`), for the momenta of a square lattice.

## Main definitions

* `LGT.FermionFock.modeCdag`, `LGT.FermionFock.modeC` — the operators of a family of modes.
* `LGT.FermionFock.filledState` — the state with a set of modes occupied.
* `LGT.FermionFock.bcsState` — the state of BCS type.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {κ n : Type*} [Fintype n] [DecidableEq n]

/-- **The creation operator of a mode**, `ψ†_k = Σ_x U_{kx} c†_x`. Source: arXiv:1507.08837,
`FTconv`, lines 910–914. -/
def modeCdag (U : Matrix κ n ℂ) (k : κ) : Module.End ℂ (Fock n) :=
  ∑ x, U k x • cdag x

/-- **The annihilation operator of a mode**, `ψ_k = Σ_x \bar{U_{kx}} c_x`. -/
def modeC (U : Matrix κ n ℂ) (k : κ) : Module.End ℂ (Fock n) :=
  ∑ x, star (U k x) • c x

/-! ### The canonical anticommutation relations -/

section Relations

variable (U : Matrix κ n ℂ)

theorem modeCdag_eq_field (k : κ) : modeCdag U k = field (Sum.elim 0 (U k)) := by
  rw [field_elim]
  simp [modeCdag]

theorem modeC_eq_field (k : κ) : modeC U k = field (Sum.elim (star (U k)) 0) := by
  rw [field_elim]
  simp [modeC]

theorem modeCdag_mul_modeCdag (k l : κ) :
    modeCdag U k * modeCdag U l = -(modeCdag U l * modeCdag U k) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [modeCdag_eq_field, modeCdag_eq_field, field_mul_field, Fintype.sum_sum_type]
  simp

omit [DecidableEq n] in
theorem modeC_mul_modeC (k l : κ) : modeC U k * modeC U l = -(modeC U l * modeC U k) := by
  classical
  refine eq_neg_of_add_eq_zero_left ?_
  rw [modeC_eq_field, modeC_eq_field, field_mul_field, Fintype.sum_sum_type]
  simp

variable {U} in
theorem modeC_mul_modeCdag [DecidableEq κ] (hU : U * Uᴴ = 1) (k l : κ) :
    modeC U k * modeCdag U l = (if k = l then 1 else 0) - modeCdag U l * modeC U k := by
  refine eq_sub_of_add_eq ?_
  rw [modeC_eq_field, modeCdag_eq_field, field_mul_field, Fintype.sum_sum_type]
  have h := congrFun₂ hU l k
  rw [Matrix.mul_apply] at h
  simp only [conjTranspose_apply] at h
  simp only [Sum.swap_inl, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Sum.swap_inr, Pi.star_apply, mul_comm (star _), h,
    Matrix.one_apply, eq_comm (a := l)]
  split_ifs
  · exact one_smul _ _
  · exact zero_smul _ _

theorem modeCdag_mul_self (k : κ) : modeCdag U k * modeCdag U k = 0 := by
  have h : (2 : ℂ) • (modeCdag U k * modeCdag U k) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr (modeCdag_mul_modeCdag U k k)
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem fockInner_modeCdag_left (k : κ) (u v : Fock n) :
    fockInner n (modeCdag U k u) v = fockInner n u (modeC U k v) := by
  simp only [modeCdag, modeC, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ,
    fockInner_cdag_left]
  rfl

theorem fockInner_modeC_left (k : κ) (u v : Fock n) :
    fockInner n (modeC U k u) v = fockInner n u (modeCdag U k v) := by
  simp only [modeCdag, modeC, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ,
    fockInner_c_left, starRingEnd_apply, star_star]
  rfl

theorem fockInner_one_modeCdag (k : κ) (v : Fock n) : fockInner n 1 (modeCdag U k v) = 0 := by
  simp [modeCdag, fockInner_one_cdag]

omit [DecidableEq n] in
theorem modeC_one (k : κ) : modeC U k (1 : Fock n) = 0 := by
  simp [modeC]

variable {U}

theorem modeC_modeCdag_apply [DecidableEq κ] (hU : U * Uᴴ = 1) (k l : κ) (y : Fock n) :
    modeC U k (modeCdag U l y) = (if k = l then y else 0) - modeCdag U l (modeC U k y) := by
  rw [← mul_apply_eq_comp, modeC_mul_modeCdag hU, LinearMap.sub_apply, mul_apply_eq_comp]
  split_ifs <;> rfl

theorem modeCdag_modeCdag_apply (k l : κ) (y : Fock n) :
    modeCdag U k (modeCdag U l y) = -modeCdag U l (modeCdag U k y) := by
  rw [← mul_apply_eq_comp, modeCdag_mul_modeCdag, LinearMap.neg_apply, mul_apply_eq_comp]

/-- An operator that anticommutes with two operators commutes with their product. -/
private theorem commute_mul_of_neg {R : Type*} [Ring R] {x a b : R} (ha : x * a = -(a * x))
    (hb : x * b = -(b * x)) : Commute x (a * b) := by
  rw [Commute, SemiconjBy, ← mul_assoc, ha, neg_mul, mul_assoc, hb, mul_neg, neg_neg, mul_assoc]

/-- **The reflection of a mode**: the second quantization of `1 - 2 |u⟩⟨u|` is `1 - 2 ψ†ψ` for the
mode with the wave function `u`, the parity of this mode if `u` is normalized. -/
theorem secondQ_reflection (k : κ) :
    secondQ (1 - (2 : ℂ) • vecMulVec (U k) (star (U k))) =
      1 - (2 : ℂ) • (modeCdag U k * modeC U k) := by
  have hc : ∀ (a : n) (x : Fock n), modeC U k (cdag a x) =
      star (U k a) • x - cdag a (modeC U k x) := fun a x ↦ by
    rw [modeC_eq_field, ← nambu_inl, field_nambu_apply]
    rfl
  have hd : ∀ (a : n) (x : Fock n), modeCdag U k (cdag a x) = -cdag a (modeCdag U k x) :=
    fun a x ↦ by
      rw [modeCdag_eq_field, ← nambu_inl, field_nambu_apply, Sum.elim_inl, Pi.zero_apply,
        zero_smul, zero_sub]
  have h0 : ∀ y : Fock n, modeCdag U k (modeCdag U k y) = 0 := fun y ↦ by
    rw [← mul_apply_eq_comp, modeCdag_mul_self, LinearMap.zero_apply]
  refine LinearMap.ext fun x ↦ ?_
  induction x using cdag_induction with
  | h1 =>
    rw [secondQ_apply_one, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, modeC_one,
      map_zero, smul_zero, sub_zero, one_apply_eq_self]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]
  | hcdag a x hx =>
    have hs : ∀ y : Fock n, ∑ b, (1 - (2 : ℂ) • vecMulVec (U k) (star (U k))) b a • cdag b y =
        cdag a y - (2 * star (U k a)) • modeCdag U k y := fun y ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, sub_smul,
        Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, modeCdag, LinearMap.sum_apply,
        LinearMap.smul_apply, Finset.smul_sum, smul_smul, Pi.star_apply, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun b _ ↦ by congr 1; ring
    rw [secondQ_cdag_apply, hs, hx]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_sub, map_smul, hc, hd, h0, smul_zero, sub_zero]
    module

/-! ### Filled modes -/

variable (U) in
/-- **The state with the modes of a finite set occupied**, `∏_{k ∈ O} ψ†_k |Ω⟩`. The order of the
factors is chosen arbitrarily; it determines the sign. -/
def filledState (O : Finset κ) : Fock n :=
  (O.toList.map (modeCdag U)).prod 1

theorem filledState_empty : filledState U ∅ = 1 := by
  simp [filledState]

private theorem modeCdag_list_prod_of_mem {k : κ} :
    ∀ l : List κ, k ∈ l → modeCdag U k ((l.map (modeCdag U)).prod 1) = 0
  | [], h => absurd h List.not_mem_nil
  | j :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    by_cases hj : k = j
    · subst hj
      rw [← mul_apply_eq_comp, modeCdag_mul_self, LinearMap.zero_apply]
    · rw [modeCdag_modeCdag_apply, modeCdag_list_prod_of_mem l
        ((List.mem_cons.mp h).resolve_left hj), map_zero, neg_zero]

private theorem modeC_list_prod_of_notMem [DecidableEq κ] (hU : U * Uᴴ = 1) {k : κ} :
    ∀ l : List κ, k ∉ l → modeC U k ((l.map (modeCdag U)).prod 1) = 0
  | [], _ => by simpa using modeC_one U k
  | j :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, modeC_modeCdag_apply hU,
      ite_eq_right fun hj : k = j ↦ h (hj ▸ List.mem_cons_self),
      modeC_list_prod_of_notMem hU l fun h' ↦ h (List.mem_cons_of_mem _ h'), map_zero, sub_zero]

private theorem fockInner_list_prod [DecidableEq κ] (hU : U * Uᴴ = 1) :
    ∀ l : List κ, l.Nodup → fockInner n ((l.map (modeCdag U)).prod 1)
      ((l.map (modeCdag U)).prod 1) = 1
  | [], _ => by simp
  | j :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, fockInner_modeCdag_left,
      modeC_modeCdag_apply hU, ite_eq_left rfl,
      modeC_list_prod_of_notMem hU l (List.nodup_cons.mp h).1, map_zero, sub_zero]
    exact fockInner_list_prod hU l (List.nodup_cons.mp h).2

theorem modeCdag_filledState {O : Finset κ} {k : κ} (hk : k ∈ O) :
    modeCdag U k (filledState U O) = 0 :=
  modeCdag_list_prod_of_mem _ (Finset.mem_toList.mpr hk)

theorem modeC_filledState [DecidableEq κ] (hU : U * Uᴴ = 1) {O : Finset κ} {k : κ} (hk : k ∉ O) :
    modeC U k (filledState U O) = 0 :=
  modeC_list_prod_of_notMem hU _ fun h ↦ hk (Finset.mem_toList.mp h)

theorem fockInner_filledState [DecidableEq κ] (hU : U * Uᴴ = 1) (O : Finset κ) :
    fockInner n (filledState U O) (filledState U O) = 1 :=
  fockInner_list_prod hU _ O.nodup_toList

end Relations

/-! ### States of BCS type -/

/-- **The factor of a pair of modes**, `α_k + β_k ψ†_k ψ†_{k̄}`. Source: arXiv:1507.08837,
`BCSnnormd`, lines 962–968. -/
def pairFactor (U : Matrix κ n ℂ) (ν : κ → κ) (α β : κ → ℂ) (k : κ) : Module.End ℂ (Fock n) :=
  α k • 1 + β k • (modeCdag U k * modeCdag U (ν k))

variable {U : Matrix κ n ℂ} {ν : κ → κ} {α β : κ → ℂ}

theorem commute_pairFactor (k l : κ) :
    Commute (pairFactor U ν α β k) (pairFactor U ν α β l) := by
  have h : ∀ j, Commute (modeCdag U j * modeCdag U (ν j)) (modeCdag U l * modeCdag U (ν l)) :=
    fun j ↦ Commute.mul_right
      (commute_mul_of_neg (modeCdag_mul_modeCdag U l j) (modeCdag_mul_modeCdag U l (ν j))).symm
      (commute_mul_of_neg (modeCdag_mul_modeCdag U (ν l) j)
        (modeCdag_mul_modeCdag U (ν l) (ν j))).symm
  exact (((Commute.one_left _).smul_left _).add_left
    (((((Commute.one_right _).smul_right _).add_right ((h k).smul_right _))).smul_left _))

private theorem pairwise_pairFactor (S : Finset κ) :
    (S : Set κ).Pairwise (Function.onFun Commute (pairFactor U ν α β)) :=
  fun k _ l _ _ ↦ commute_pairFactor k l

/-- **The state of BCS type** `∏_{k ∈ S} (α_k + β_k ψ†_k ψ†_{k̄}) x₀`. The factors commute. Source:
arXiv:1507.08837, `BCSnormd`, `BCSnnormd`, lines 946–968. -/
def bcsState (U : Matrix κ n ℂ) (ν : κ → κ) (α β : κ → ℂ) (S : Finset κ) (x₀ : Fock n) : Fock n :=
  S.noncommProd (pairFactor U ν α β) (pairwise_pairFactor S) x₀

theorem bcsState_empty (x₀ : Fock n) : bcsState U ν α β ∅ x₀ = x₀ := by
  rw [bcsState, Finset.noncommProd_empty, one_apply_eq_self]

theorem bcsState_insert [DecidableEq κ] {S : Finset κ} {k : κ} (hk : k ∉ S) (x₀ : Fock n) :
    bcsState U ν α β (insert k S) x₀ = pairFactor U ν α β k (bcsState U ν α β S x₀) := by
  rw [bcsState, Finset.noncommProd_insert_of_notMem _ _ _ _ hk, mul_apply_eq_comp]
  rfl

theorem bcsState_eq_erase [DecidableEq κ] {S : Finset κ} {k : κ} (hk : k ∈ S) (x₀ : Fock n) :
    bcsState U ν α β S x₀ = pairFactor U ν α β k (bcsState U ν α β (S.erase k) x₀) := by
  conv_lhs => rw [← Finset.insert_erase hk]
  exact bcsState_insert (Finset.notMem_erase k S) x₀

/-- An operator that commutes with the factors acts on the vector `x₀`. -/
theorem apply_bcsState {X : Module.End ℂ (Fock n)} {S : Finset κ}
    (h : ∀ k ∈ S, Commute X (modeCdag U k * modeCdag U (ν k))) (x₀ : Fock n) :
    X (bcsState U ν α β S x₀) = bcsState U ν α β S (X x₀) := by
  have h1 : Commute X (S.noncommProd (pairFactor U ν α β) (pairwise_pairFactor S)) :=
    Finset.noncommProd_commute _ _ _ _ fun k hk ↦
      ((Commute.one_right X).smul_right _).add_right ((h k hk).smul_right _)
  rw [bcsState, ← mul_apply_eq_comp, h1.eq]
  rfl

/-- The annihilation operators of modes outside the pairs commute with the factors. -/
theorem commute_modeC [DecidableEq κ] (hU : U * Uᴴ = 1) {j k : κ} (h1 : j ≠ k) (h2 : j ≠ ν k) :
    Commute (modeC U j) (modeCdag U k * modeCdag U (ν k)) :=
  commute_mul_of_neg (by rw [modeC_mul_modeCdag hU, ite_eq_right h1, zero_sub])
    (by rw [modeC_mul_modeCdag hU, ite_eq_right h2, zero_sub])

theorem commute_modeCdag (j k : κ) :
    Commute (modeCdag U j) (modeCdag U k * modeCdag U (ν k)) :=
  commute_mul_of_neg (modeCdag_mul_modeCdag U j k) (modeCdag_mul_modeCdag U j (ν k))

section Properties

variable [DecidableEq κ] (hU : U * Uᴴ = 1) (hν : Function.Involutive ν) {S : Finset κ}
  (hS : ∀ k ∈ S, ν k ∉ S) {x₀ : Fock n}
  (hx : ∀ k, k ∈ S ∨ ν k ∈ S → modeC U k x₀ = 0)

include hU hν hS hx

/-- The other factors leave the modes `k` and `k̄` empty. -/
private theorem modeC_erase {k j : κ} (hk : k ∈ S) (hj : j = k ∨ j = ν k) :
    modeC U j (bcsState U ν α β (S.erase k) x₀) = 0 := by
  rw [apply_bcsState (fun l hl ↦ ?_), hx, bcsState, map_zero]
  · rcases hj with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr (by rwa [hν k])
  · have hlS := Finset.mem_of_mem_erase hl
    have hlk := Finset.ne_of_mem_erase hl
    refine commute_modeC hU ?_ ?_
    · rcases hj with rfl | rfl
      · exact hlk.symm
      · exact fun h ↦ hS k hk (h ▸ hlS)
    · rcases hj with rfl | rfl
      · intro h
        exact hS l hlS (h ▸ hk)
      · exact fun h ↦ hlk (hν.injective h).symm

omit [DecidableEq n] [DecidableEq κ] hU hν hx in
private theorem nu_ne {k : κ} (hk : k ∈ S) : ν k ≠ k := fun h ↦ hS k hk (h.symm ▸ hk)

/-- `ψ_k` on a state of BCS type leaves the creation operator of the partner. -/
private theorem modeC_bcsState_eq {k : κ} (hk : k ∈ S) :
    modeC U k (bcsState U ν α β S x₀) =
        β k • modeCdag U (ν k) (bcsState U ν α β (S.erase k) x₀) ∧
      modeC U (ν k) (bcsState U ν α β S x₀) =
        -(β k • modeCdag U k (bcsState U ν α β (S.erase k) x₀)) := by
  have hne := nu_ne hS hk
  have h1 := modeC_erase (α := α) (β := β) hU hν hS hx hk (Or.inl rfl)
  have h2 := modeC_erase (α := α) (β := β) hU hν hS hx hk (Or.inr rfl)
  rw [bcsState_eq_erase hk]
  simp only [pairFactor, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_add, map_smul, modeC_modeCdag_apply hU, h1, h2, ite_true,
    ite_eq_right hne, ite_eq_right hne.symm, map_zero, sub_zero, smul_zero, zero_sub, zero_add,
    smul_neg]
  exact ⟨trivial, trivial⟩

omit hU hν hS hx in
private theorem modeCdag_bcsState_eq {k : κ} (hk : k ∈ S) :
    modeCdag U k (bcsState U ν α β S x₀) =
        α k • modeCdag U k (bcsState U ν α β (S.erase k) x₀) ∧
      modeCdag U (ν k) (bcsState U ν α β S x₀) =
        α k • modeCdag U (ν k) (bcsState U ν α β (S.erase k) x₀) := by
  have h0 : ∀ j (y : Fock n), modeCdag U j (modeCdag U j y) = 0 := fun j y ↦ by
    rw [← mul_apply_eq_comp, modeCdag_mul_self, LinearMap.zero_apply]
  rw [bcsState_eq_erase hk]
  simp only [pairFactor, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    mul_apply_eq_comp, map_add, map_smul]
  constructor
  · rw [h0, smul_zero, add_zero]
  · rw [modeCdag_modeCdag_apply (ν k) k, h0, map_zero, neg_zero, smul_zero, add_zero]

/-- **The annihilators of a state of BCS type**: `α_k ψ_k = β_k ψ†_{k̄}` for `k ∈ S`. -/
theorem smul_modeC_bcsState {k : κ} (hk : k ∈ S) :
    α k • modeC U k (bcsState U ν α β S x₀) =
      β k • modeCdag U (ν k) (bcsState U ν α β S x₀) := by
  rw [(modeC_bcsState_eq hU hν hS hx hk).1, (modeCdag_bcsState_eq hk).2, smul_comm]

/-- `α_k ψ_{k̄} = -β_k ψ†_k` on a state of BCS type, for `k ∈ S`. -/
theorem smul_modeC_bcsState' {k : κ} (hk : k ∈ S) :
    α k • modeC U (ν k) (bcsState U ν α β S x₀) =
      -(β k • modeCdag U k (bcsState U ν α β S x₀)) := by
  rw [(modeC_bcsState_eq hU hν hS hx hk).2, (modeCdag_bcsState_eq hk).1, smul_comm,
    smul_neg]

/-- The norm of one creation operator on an empty mode. -/
private theorem fockInner_modeCdag_erase {k j : κ} (hk : k ∈ S) (hj : j = k ∨ j = ν k) :
    fockInner n (modeCdag U j (bcsState U ν α β (S.erase k) x₀))
        (modeCdag U j (bcsState U ν α β (S.erase k) x₀)) =
      fockInner n (bcsState U ν α β (S.erase k) x₀) (bcsState U ν α β (S.erase k) x₀) := by
  rw [fockInner_modeCdag_left, modeC_modeCdag_apply hU, ite_eq_left rfl,
    modeC_erase hU hν hS hx hk hj, map_zero, sub_zero]

private theorem fockInner_bcsState_erase {k : κ} (hk : k ∈ S) :
    fockInner n (bcsState U ν α β S x₀) (bcsState U ν α β S x₀) =
      (star (α k) * α k + star (β k) * β k) *
        fockInner n (bcsState U ν α β (S.erase k) x₀) (bcsState U ν α β (S.erase k) x₀) := by
  have h1 := modeC_erase (α := α) (β := β) hU hν hS hx hk (Or.inl rfl)
  have h2 := fockInner_modeCdag_erase (α := α) (β := β) hU hν hS hx hk (Or.inr rfl)
  obtain ⟨h3, -⟩ := modeC_bcsState_eq (α := α) (β := β) hU hν hS hx hk
  have hP : ∀ y, pairFactor U ν α β k y = α k • y + β k • modeCdag U k (modeCdag U (ν k) y) :=
    fun y ↦ by
      simp only [pairFactor, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        mul_apply_eq_comp]
  nth_rw 1 [bcsState_eq_erase hk]
  rw [hP, map_add, LinearMap.add_apply, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply,
    LinearMap.smul_apply, fockInner_modeCdag_left, h3, map_smul, h2, bcsState_eq_erase hk, hP,
    map_add, map_smul, map_smul, ← fockInner_modeC_left, h1, map_zero, LinearMap.zero_apply]
  simp only [starRingEnd_apply, smul_eq_mul]
  ring

/-- **The norm of a state of BCS type**: `∏_{k ∈ S} (|α_k|² + |β_k|²) ‖x₀‖²`. Source:
arXiv:1507.08837, `BCSnormd`, lines 946–957. -/
theorem fockInner_bcsState :
    fockInner n (bcsState U ν α β S x₀) (bcsState U ν α β S x₀) =
      (∏ k ∈ S, (star (α k) * α k + star (β k) * β k)) * fockInner n x₀ x₀ := by
  induction S using Finset.induction_on with
  | empty => simp [bcsState_empty]
  | insert k S hk ih =>
    have h1 : ∀ j ∈ S, ν j ∉ S := fun j hj h ↦
      hS j (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem h)
    have h2 : ∀ j, j ∈ S ∨ ν j ∈ S → modeC U j x₀ = 0 := fun j hj ↦
      hx j (hj.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem)
    rw [fockInner_bcsState_erase hU hν hS hx (Finset.mem_insert_self k S),
      Finset.erase_insert hk, ih h1 h2, Finset.prod_insert hk, mul_assoc]

/-- A state of BCS type is nonzero if no factor vanishes. -/
theorem bcsState_ne_zero (h : ∀ k ∈ S, α k ≠ 0 ∨ β k ≠ 0) (hx₀ : x₀ ≠ 0) :
    bcsState U ν α β S x₀ ≠ 0 := by
  intro h0
  have h1 := fockInner_bcsState (α := α) (β := β) hU hν hS hx
  rw [h0, map_zero] at h1
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_) (fockInner_self_ne_zero hx₀)
    h1.symm
  have h2 : star (α k) * α k + star (β k) * β k = ((‖α k‖ ^ 2 + ‖β k‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    rfl
  rw [h2, Complex.ofReal_ne_zero]
  rcases h k hk with h | h
  · have := norm_pos_iff.mpr h
    positivity
  · have := norm_pos_iff.mpr h
    positivity

/-- **The occupation number of a mode**: `⟨ψ†_k ψ_k⟩ = |β_k|² / (|α_k|² + |β_k|²)`, for both modes
of the pair. With `R(k) = 1 - 2 ⟨ψ†_k ψ_k⟩` this is `R = (|α|² - |β|²)/(|α|² + |β|²)`. Source:
arXiv:1507.08837, `BCSfuncs0`, lines 970–978. -/
theorem expect_number_bcsState (hαβ : ∀ k ∈ S, α k ≠ 0 ∨ β k ≠ 0) (hx₀ : x₀ ≠ 0) {k j : κ}
    (hk : k ∈ S) (hj : j = k ∨ j = ν k) :
    expect (bcsState U ν α β S x₀) (modeCdag U j * modeC U j) =
      star (β k) * β k / (star (α k) * α k + star (β k) * β k) := by
  have h0 := fockInner_self_ne_zero (bcsState_ne_zero hU hν hS hx hαβ hx₀)
  have h1 := fockInner_bcsState_erase (α := α) (β := β) hU hν hS hx hk
  rw [h1] at h0
  obtain ⟨h2, h3⟩ := modeC_bcsState_eq (α := α) (β := β) hU hν hS hx hk
  have h4 : fockInner n (bcsState U ν α β S x₀) (modeCdag U j (modeC U j (bcsState U ν α β S x₀))) =
      star (β k) * β k *
        fockInner n (bcsState U ν α β (S.erase k) x₀) (bcsState U ν α β (S.erase k) x₀) := by
    rw [← fockInner_modeC_left]
    rcases hj with rfl | rfl
    · rw [h2, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        fockInner_modeCdag_erase hU hν hS hx hk (Or.inr rfl)]
      simp only [starRingEnd_apply, smul_eq_mul]
      ring
    · rw [h3, map_neg, map_neg, LinearMap.neg_apply, neg_neg, map_smul, map_smulₛₗ,
        LinearMap.smul_apply, fockInner_modeCdag_erase hU hν hS hx hk (Or.inl rfl)]
      simp only [starRingEnd_apply, smul_eq_mul]
      ring
  rw [expect_apply, mul_apply_eq_comp, h4, h1, mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]

/-- **The pairing amplitude**: `⟨ψ_{k̄} ψ_k⟩ = ᾱ_k β_k / (|α_k|² + |β_k|²)`, half of the source's
`Δ(k) = 2 ᾱ β / (|α|² + |β|²)`. Source: arXiv:1507.08837, `BCSfuncs0`, lines 970–978. -/
theorem expect_pair_bcsState (hαβ : ∀ k ∈ S, α k ≠ 0 ∨ β k ≠ 0) (hx₀ : x₀ ≠ 0) {k : κ}
    (hk : k ∈ S) :
    expect (bcsState U ν α β S x₀) (modeC U (ν k) * modeC U k) =
      star (α k) * β k / (star (α k) * α k + star (β k) * β k) := by
  have h0 := fockInner_self_ne_zero (bcsState_ne_zero hU hν hS hx hαβ hx₀)
  have h1 := fockInner_bcsState_erase (α := α) (β := β) hU hν hS hx hk
  rw [h1] at h0
  obtain ⟨h2, -⟩ := modeC_bcsState_eq (α := α) (β := β) hU hν hS hx hk
  obtain ⟨-, h3⟩ := modeCdag_bcsState_eq (U := U) (ν := ν) (α := α) (β := β) (x₀ := x₀) hk
  have h4 : fockInner n (bcsState U ν α β S x₀)
      (modeC U (ν k) (modeC U k (bcsState U ν α β S x₀))) = star (α k) * β k *
        fockInner n (bcsState U ν α β (S.erase k) x₀) (bcsState U ν α β (S.erase k) x₀) := by
    rw [← fockInner_modeCdag_left, h2, h3, map_smul, map_smulₛₗ, LinearMap.smul_apply,
      fockInner_modeCdag_erase hU hν hS hx hk (Or.inr rfl)]
    simp only [starRingEnd_apply, smul_eq_mul]
    ring
  rw [expect_apply, mul_apply_eq_comp, h4, h1, mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]

end Properties

/-- **The vacuum amplitude** of a state of BCS type is `∏_{k ∈ S} α_k ⟨Ω|x₀⟩`. -/
theorem fockInner_one_bcsState (S : Finset κ) (x₀ : Fock n) :
    fockInner n 1 (bcsState U ν α β S x₀) = (∏ k ∈ S, α k) * fockInner n 1 x₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bcsState_empty]
  | insert k S hk ih =>
    rw [bcsState_insert hk, Finset.prod_insert hk, mul_assoc, ← ih, pairFactor]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      map_add, map_smul, fockInner_one_modeCdag, smul_eq_mul, mul_zero, add_zero]

/-! ### The characterization by annihilators -/

/-- **Representatives of the pairs of an involution**: there is a set that contains exactly one of
`k`, `k̄` whenever they are different, and no `k` with `k̄ = k`. -/
theorem exists_representatives [Finite κ] (hν : Function.Involutive ν) :
    ∃ S : Finset κ, (∀ k ∈ S, ν k ∉ S) ∧ ∀ k, ν k ≠ k → k ∈ S ∨ ν k ∈ S := by
  classical
  have := Fintype.ofFinite κ
  let f := Fintype.equivFin κ
  refine ⟨Finset.univ.filter fun k ↦ f k < f (ν k), fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hν k, not_lt] at hk ⊢
    exact hk.le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hν k]
    exact (lt_or_gt_of_ne fun h ↦ hk (f.injective h).symm)

omit [DecidableEq n] in
/-- Combinations of the modes with nonzero coefficients are linearly independent. -/
private theorem linearIndependent_modes [Finite κ] [DecidableEq κ] (hU : U * Uᴴ = 1)
    (hν : Function.Involutive ν) {a d : κ → ℂ} (h : ∀ k, a k ≠ 0 ∨ d k ≠ 0) :
    LinearIndependent ℂ fun k ↦ (Sum.elim (a k • star (U k)) (d k • U (ν k)) : n ⊕ n → ℂ) := by
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro g hg l
  have h1 : ∀ k l, ∑ x, U k x * star (U l x) = if k = l then 1 else 0 := fun k l ↦ by
    have h := congrFun₂ hU k l
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have h3 : ∑ k, g k * a k * (if l = k then 1 else 0) = 0 := by
    simp only [← h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h2 := congrFun hg (Sum.inl x)
    simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, Pi.star_apply,
      Pi.zero_apply] at h2
    rw [← mul_zero (U l x), ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h4 : ∑ k, g k * d k * (if ν k = ν l then 1 else 0) = 0 := by
    simp only [← h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h2 := congrFun hg (Sum.inr x)
    simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Pi.zero_apply] at h2
    rw [← mul_zero (star (U (ν l) x)), ← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [hν.injective.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h3 h4
  rcases h l with h | h
  · exact (mul_eq_zero.mp h3).resolve_right h
  · exact (mul_eq_zero.mp h4).resolve_right h

/-- The field of a combination of the modes. -/
private theorem field_modes (a d : ℂ) (k l : κ) (v : Fock n) :
    field (Sum.elim (a • star (U k)) (d • U l)) v = a • modeC U k v + d • modeCdag U l v := by
  have h : (Sum.elim (a • star (U k)) (d • U l) : n ⊕ n → ℂ) =
      a • (Sum.elim (star (U k)) 0 : n ⊕ n → ℂ) + d • (Sum.elim 0 (U l) : n ⊕ n → ℂ) := by
    ext (x | x) <;> simp
  rw [h, map_add, map_smul, map_smul, ← modeC_eq_field, ← modeCdag_eq_field]
  rfl

/-- **Annihilators anticommute**: if `a ψ_k + d ψ†_l` and `a' ψ_l + d' ψ†_k` annihilate a nonzero
vector, then `a d' + d a' = 0`. -/
theorem mul_add_mul_eq_zero_of_annihilate [DecidableEq κ] (hU : U * Uᴴ = 1) {k l : κ}
    {a d a' d' : ℂ} {v : Fock n} (hv : v ≠ 0) (h1 : a • modeC U k v + d • modeCdag U l v = 0)
    (h2 : a' • modeC U l v + d' • modeCdag U k v = 0) : a * d' + d * a' = 0 := by
  have h3 := sum_mul_swap_eq_zero_of_mem_annihilators hv
    (mem_annihilators.mpr ((field_modes a d k l v).trans h1))
    (mem_annihilators.mpr ((field_modes a' d' l k v).trans h2))
  have h4 : ∀ k, ∑ x, U k x * star (U k x) = 1 := fun k ↦ by
    have h := congrFun₂ hU k k
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [Fintype.sum_sum_type] at h3
  simp only [Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply] at h3
  have h5 : ∑ x, d * U l x * (a' * star (U l x)) = d * a' := by
    rw [← mul_one (d * a'), ← h4 l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 : ∑ x, a * star (U k x) * (d' * U k x) = a * d' := by
    rw [← mul_one (a * d'), ← h4 k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h5, h6] at h3
  rw [add_comm, h3]

/-- **States of BCS type are determined by their annihilators.** Let `U` be a complete orthonormal
family of modes, let `S` contain exactly one label of every pair with `k̄ ≠ k`, and let `v` be a
nonzero vector with `α_k ψ_k v = β_k ψ†_{k̄} v` and `α_k ψ_{k̄} v = -β_k ψ†_k v` for `k ∈ S`,
where `(α_k, β_k) ≠ 0`, and with `ψ†_k v = 0` for `k ∈ O` and `ψ_k v = 0` for the other labels with
`k̄ = k`. Then `v` is a nonzero multiple of
`∏_{k ∈ S} (α_k + β_k ψ†_k ψ†_{k̄}) ∏_{k ∈ O} ψ†_k |Ω⟩`. Source: arXiv:1507.08837,
lines 946–968. -/
theorem exists_eq_smul_bcsState [Fintype κ] [DecidableEq κ] (hU : U * Uᴴ = 1)
    (hκ : Fintype.card κ = Fintype.card n) (hν : Function.Involutive ν) {S O : Finset κ}
    (hS : ∀ k ∈ S, ν k ∉ S) (hS' : ∀ k, ν k ≠ k → k ∈ S ∨ ν k ∈ S) (hO : ∀ k ∈ O, ν k = k)
    (hαβ : ∀ k ∈ S, α k ≠ 0 ∨ β k ≠ 0) {v : Fock n} (hv : v ≠ 0)
    (h1 : ∀ k ∈ S, α k • modeC U k v = β k • modeCdag U (ν k) v)
    (h2 : ∀ k ∈ S, α k • modeC U (ν k) v = -(β k • modeCdag U k v))
    (h3 : ∀ k ∈ O, modeCdag U k v = 0) (h4 : ∀ k, ν k = k → k ∉ O → modeC U k v = 0) :
    ∃ z : ℂ, z ≠ 0 ∧ v = z • bcsState U ν α β S (filledState U O) := by
  have hSO : ∀ k, k ∈ S ∨ ν k ∈ S → k ∉ O := by
    intro k hk hkO
    have h := hO k hkO
    rcases hk with hk | hk
    · exact hS k hk (h.symm ▸ hk)
    · exact hS (ν k) hk (by rwa [hν k, ← h])
  have hx : ∀ k, k ∈ S ∨ ν k ∈ S → modeC U k (filledState U O) = 0 := fun k hk ↦
    modeC_filledState hU (hSO k hk)
  have hx₀ : filledState U O ≠ 0 := fun h ↦ by
    have h' := fockInner_filledState hU O
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  have hw := bcsState_ne_zero (α := α) (β := β) hU hν hS hx hαβ hx₀
  -- the coefficients of the annihilators
  let a : κ → ℂ := fun k ↦ if k ∈ S then α k else if ν k ∈ S then α (ν k) else
    if k ∈ O then 0 else 1
  let d : κ → ℂ := fun k ↦ if k ∈ S then -β k else if ν k ∈ S then β (ν k) else
    if k ∈ O then 1 else 0
  have had : ∀ k, a k ≠ 0 ∨ d k ≠ 0 := by
    intro k
    simp only [a, d]
    split_ifs with h h' h''
    · exact (hαβ k h).imp id neg_ne_zero.mpr
    · exact hαβ _ h'
    · exact Or.inr one_ne_zero
    · exact Or.inl one_ne_zero
  have key : ∀ u : Fock n, (∀ k ∈ S, α k • modeC U k u = β k • modeCdag U (ν k) u) →
      (∀ k ∈ S, α k • modeC U (ν k) u = -(β k • modeCdag U k u)) →
      (∀ k ∈ O, modeCdag U k u = 0) → (∀ k, ν k = k → k ∉ O → modeC U k u = 0) →
      ∀ k, field (Sum.elim (a k • star (U k)) (d k • U (ν k))) u = 0 := by
    intro u h1 h2 h3 h4 k
    rw [field_modes]
    simp only [a, d]
    split_ifs with h h' h''
    · rw [h1 k h, neg_smul, add_neg_cancel]
    · have h5 := h2 (ν k) h'
      rw [hν k] at h5
      rw [h5, neg_add_cancel]
    · rw [hO k h'', h3 k h'', smul_zero, zero_smul, add_zero]
    · have h5 : ν k = k := by
        by_contra h5
        exact (hS' k h5).elim h h'
      rw [h4 k h5 h'', smul_zero, zero_smul, add_zero]
  obtain ⟨z, hz⟩ := exists_eq_smul_of_field_eq_zero hw hκ (linearIndependent_modes hU hν had)
    (key _ (fun k hk ↦ smul_modeC_bcsState hU hν hS hx hk)
      (fun k hk ↦ smul_modeC_bcsState' hU hν hS hx hk)
      (fun k hk ↦ by
        rw [apply_bcsState fun j _ ↦ commute_modeCdag k j, modeCdag_filledState hk, bcsState,
          map_zero])
      (fun k hk hkO ↦ by
        rw [apply_bcsState fun j hj ↦ commute_modeC hU ?_ ?_, modeC_filledState hU hkO, bcsState,
          map_zero]
        · rintro rfl
          exact hS k hj (hk.symm ▸ hj)
        · rintro rfl
          rw [hν j] at hk
          exact hS j hj (hk ▸ hj)))
    (key v h1 h2 h3 h4)
  exact ⟨z, fun h ↦ hv (by rw [hz, h, zero_smul]), hz⟩

/-! ### States of BCS type up to a factor -/

section Proportional

variable {α' β' : κ → ℂ}

/-- A pair with `α_k = β_k = 0` annihilates the state. -/
theorem bcsState_eq_zero {S : Finset κ} {k : κ} (hk : k ∈ S) (hα : α k = 0) (hβ : β k = 0)
    (x₀ : Fock n) : bcsState U ν α β S x₀ = 0 := by
  classical
  rw [bcsState_eq_erase hk, pairFactor, hα, hβ, zero_smul, zero_smul, add_zero,
    LinearMap.zero_apply]

/-- A state of BCS type depends on the pairs `(α_k, β_k)` up to a factor only. -/
theorem exists_bcsState_eq_smul {S : Finset κ} (h : ∀ k ∈ S, α' k ≠ 0 ∨ β' k ≠ 0)
    (h' : ∀ k ∈ S, α k * β' k = α' k * β k) (x₀ : Fock n) :
    ∃ z : ℂ, bcsState U ν α β S x₀ = z • bcsState U ν α' β' S x₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by rw [bcsState_empty, bcsState_empty, one_smul]⟩
  | insert k S hk ih =>
    obtain ⟨z, hz⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      fun j hj ↦ h' j (Finset.mem_insert_of_mem hj)
    have h1 := h' k (Finset.mem_insert_self k S)
    obtain ⟨a, ha, hb⟩ : ∃ a, α k = a * α' k ∧ β k = a * β' k := by
      rcases h k (Finset.mem_insert_self k S) with h2 | h2
      · exact ⟨α k / α' k, (div_mul_cancel₀ _ h2).symm, by
          field_simp
          linear_combination -h1⟩
      · exact ⟨β k / β' k, by
          field_simp
          linear_combination h1, (div_mul_cancel₀ _ h2).symm⟩
    refine ⟨a * z, ?_⟩
    rw [bcsState_insert hk, bcsState_insert hk, hz, map_smul, pairFactor, pairFactor, ha, hb,
      mul_smul, mul_smul, ← smul_add, LinearMap.smul_apply, smul_smul, mul_comm z]

/-- **Two states of BCS type that are proportional have the same functions `α, β` up to factors**:
if they are not zero, then `α_k β'_k = α'_k β_k` for every pair. Together with
`exists_bcsState_eq_smul`, the ratios `[α_k : β_k]` are a complete invariant of the state up to a
factor. -/
theorem mul_eq_mul_of_bcsState_eq_smul [DecidableEq κ] (hU : U * Uᴴ = 1)
    (hν : Function.Involutive ν) {S : Finset κ} (hS : ∀ k ∈ S, ν k ∉ S) {x₀ : Fock n}
    (hx : ∀ k, k ∈ S ∨ ν k ∈ S → modeC U k x₀ = 0) {z : ℂ}
    (h : bcsState U ν α β S x₀ = z • bcsState U ν α' β' S x₀) (h0 : bcsState U ν α β S x₀ ≠ 0)
    {k : κ} (hk : k ∈ S) : α k * β' k = α' k * β k := by
  have h1 : α k • modeC U k (bcsState U ν α β S x₀) +
      (-β k) • modeCdag U (ν k) (bcsState U ν α β S x₀) = 0 := by
    rw [smul_modeC_bcsState hU hν hS hx hk, neg_smul, add_neg_cancel]
  have h2 : α' k • modeC U (ν k) (bcsState U ν α β S x₀) +
      β' k • modeCdag U k (bcsState U ν α β S x₀) = 0 := by
    rw [h, map_smul, map_smul, smul_comm, smul_modeC_bcsState' hU hν hS hx hk, smul_neg,
      smul_comm (β' k) z, neg_add_cancel]
  linear_combination mul_add_mul_eq_zero_of_annihilate hU h0 h1 h2

end Proportional

end FermionFock

end LGT
