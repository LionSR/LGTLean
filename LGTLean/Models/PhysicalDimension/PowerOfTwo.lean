/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Models.PhysicalDimension.WrappedBinomial
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of the physical space of a `ℤ_N` gauge theory with staggered fermions

On a connected lattice with `V` sites, half of them odd, and `E` links, the space of states that
satisfy every Gauss law of the `ℤ_N` gauge theory with staggered fermions has the dimension
```
D = N^{E - V + 1} Σ_{r ∈ ℤ} binom(V, V/2 + r N)
```
(`LGT.finrank_staggeredPhysical_mul`). For `N = 2` this is `2^E`. **For `N = 2^{η+2}` and `V > 2`
it is never a power of two** (`LGT.finrank_staggeredPhysical_ne_two_pow`), so the physical space
is not the space stabilized by a group of Pauli operators in any encoding by qubits.

This is a conjecture of Turco, Spagnoli and Roggero, arXiv:2607.14861, Appendix
`app:number_physical_states`: "we conjecture that `V = 2` is the only case where `D` is a power of
`2` with `N > 2`". There `N = 2^η` (Section `sec:LGT`), the lattice is a hypercubic torus, the
formula for `D` is equation `number-of-physical-states`, and the case `N > V/2` is proved. The
dimension of the space stabilized by a group of Pauli operators is not treated here.

**Generality.** Any finite connected lattice, with any set of odd sites that has `V/2` elements.

## Main definitions

* `LGT.staggeredCharge` — the charge of a site, `n_s` in the source.
* `LGT.staggeredGauss` — the Gauss operator `G_s`.
* `LGT.staggeredPhysical` — the states with `G_s ψ = ψ` for every site.

## Main results

* `LGT.Lattice.exists_divergence_eq` — on a connected lattice every charge distribution of total
  charge zero is a divergence.
* `LGT.finrank_staggeredPhysical_mul` — the dimension of the physical space.
* `LGT.finrank_staggeredPhysical_ne_two_pow` — it is not a power of two.
* `LGT.finrank_staggeredPhysical_hypercubicTorus_ne_two_pow` — the case of the hypercubic torus,
  as conjectured.
-/

open Finset

namespace LGT

/-! ### Fluxes with a prescribed divergence -/

namespace Lattice

variable {V E X : Type*} {Λ : Lattice V E} [DecidableEq V] [Fintype V] [Fintype E]
  [AddCommGroup X]

/-- On a connected lattice every charge distribution of total charge zero is the divergence of a
flux. -/
theorem exists_divergence_eq (hΛ : ∀ x y, Nonempty (Λ.Path x y)) {q : V → X}
    (hq : ∑ v, q v = 0) : ∃ l : E → X, ∀ v, Λ.divergence l v = q v := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
  · exact ⟨0, fun v ↦ (hV.false v).elim⟩
  refine ⟨∑ x, fun e ↦ (hΛ x r).some.flow e • q x, fun v ↦ ?_⟩
  simp only [divergence_sum, divergence_zsmul_right, Path.divergence_flow, sub_smul, ite_smul,
    one_smul, zero_smul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  split_ifs <;> simp [hq]

/-- On a connected lattice, the number of fluxes with a prescribed divergence of total charge
zero is `|X|^{E - V + 1}`. -/
theorem card_divergence_eq_mul [Finite X] [Nonempty V]
    (hΛ : ∀ x y, Nonempty (Λ.Path x y)) {q : V → X} (hq : ∑ v, q v = 0) :
    Nat.card {l : E → X // ∀ v, Λ.divergence l v = q v} * Nat.card X ^ Fintype.card V =
      Nat.card X ^ (Fintype.card E + 1) := by
  classical
  let δ : (E → X) →+ (V → X) :=
    { toFun := fun l v ↦ Λ.divergence l v
      map_zero' := funext fun v ↦ divergence_zero v
      map_add' := fun l k ↦ funext fun v ↦ divergence_add l k v }
  let σ : (V → X) →+ X :=
    { toFun := fun q ↦ ∑ v, q v
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [sum_add_distrib] }
  have hrange : δ.range = σ.ker := by
    ext p
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨l, rfl⟩
      exact sum_divergence l
    · obtain ⟨l, hl⟩ := exists_divergence_eq hΛ (q := p) hp
      exact ⟨l, funext hl⟩
  have hσ : Function.Surjective σ := fun x ↦
    ⟨Pi.single (Classical.arbitrary V) x, by simp [σ]⟩
  have h1 : Nat.card δ.ker * Nat.card δ.range = Nat.card X ^ Fintype.card E := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index, Nat.card_fun,
      Nat.card_eq_fintype_card (α := E)]
  have h2 : Nat.card δ.range * Nat.card X = Nat.card X ^ Fintype.card V := by
    have h := σ.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hσ, AddSubgroup.card_top,
      Nat.card_fun, Nat.card_eq_fintype_card (α := V)] at h
    rw [hrange, h]
  -- translation by one solution identifies the fluxes with the kernel
  have h3 : Nat.card {l : E → X // ∀ v, Λ.divergence l v = q v} = Nat.card δ.ker := by
    obtain ⟨l₀, hl₀⟩ := exists_divergence_eq hΛ hq
    refine Nat.card_congr ((Equiv.subRight l₀).subtypeEquiv fun l ↦ ?_)
    refine Iff.trans ?_ (AddMonoidHom.mem_ker (f := δ)).symm
    refine Iff.trans ?_ funext_iff.symm
    refine forall_congr' fun v ↦ ?_
    change _ ↔ Λ.divergence (l - l₀) v = 0
    rw [divergence_sub, hl₀, sub_eq_zero]
  rw [h3, ← h2, ← mul_assoc, h1, pow_succ]

end Lattice

/-! ### The physical space -/

section Physical

variable {V E : Type*} (Λ : Lattice V E) (N : ℕ) (odd : Finset V) [DecidableEq V]

/-- **The staggered charge** `n_s = ψ†_s ψ_s - (1 - (-1)^{|s|}) / 2` of the site `v`, where `s` is
the set of the occupied sites and `odd` that of the odd ones.
Source: arXiv:2607.14861, Section `sec:LGT`. -/
def staggeredCharge (s : Finset V) (v : V) : ℤ :=
  (if v ∈ s then 1 else 0) - if v ∈ odd then 1 else 0

variable [Fintype E] [NeZero N]

/-- **The Gauss operator** `G_s = q_s† Π_l P†_{s,l} P_{s-l,l}` on the wave functions of the
occupied sites and the fluxes: multiplication by `e^{2πi (n_s - div_s l) / N}`.
Source: arXiv:2607.14861, equation `eq:Gauss_operators`. -/
noncomputable def staggeredGauss (v : V) :
    Module.End ℂ (Finset V × (E → ZMod N) → ℂ) where
  toFun ψ x := ZMod.stdAddChar ((staggeredCharge odd x.1 v : ZMod N) - Λ.divergence x.2 v) * ψ x
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

/-- **The physical space**: the states with `G_s ψ = ψ` for every site `s`.
Source: arXiv:2607.14861, Section `sec:LGT`. -/
def staggeredPhysical : Submodule ℂ (Finset V × (E → ZMod N) → ℂ) where
  carrier := {ψ | ∀ v, staggeredGauss Λ N odd v ψ = ψ}
  add_mem' h h' v := by rw [map_add, h v, h' v]
  zero_mem' v := map_zero _
  smul_mem' c ψ h v := by rw [map_smul, h v]

/-- The Gauss laws of a configuration of occupied sites and fluxes. -/
private def SatisfiesGauss (x : Finset V × (E → ZMod N)) : Prop :=
  ∀ v, Λ.divergence x.2 v = (staggeredCharge odd x.1 v : ZMod N)

variable {Λ N odd}

/-- The physical states are the wave functions supported on the configurations that satisfy the
Gauss laws. -/
private lemma mem_staggeredPhysical {ψ : Finset V × (E → ZMod N) → ℂ} :
    ψ ∈ staggeredPhysical Λ N odd ↔ ∀ x, ¬ SatisfiesGauss Λ N odd x → ψ x = 0 := by
  constructor
  · intro h x hx
    obtain ⟨v, hv⟩ := not_forall.1 hx
    have h1 : ZMod.stdAddChar ((staggeredCharge odd x.1 v : ZMod N) - Λ.divergence x.2 v) * ψ x =
        ψ x := congrFun (h v) x
    by_contra h0
    have h2 := mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N))] at h2
    exact hv (sub_eq_zero.1 (ZMod.injective_stdAddChar h2)).symm
  · intro h v
    funext x
    change ZMod.stdAddChar ((staggeredCharge odd x.1 v : ZMod N) - Λ.divergence x.2 v) * ψ x = ψ x
    by_cases hx : SatisfiesGauss Λ N odd x
    · rw [hx v, sub_self, AddChar.map_zero_eq_one, one_mul]
    · rw [h x hx, mul_zero]

private lemma finrank_staggeredPhysical [Finite V] :
    Module.finrank ℂ (staggeredPhysical Λ N odd) =
      Nat.card {x : Finset V × (E → ZMod N) // SatisfiesGauss Λ N odd x} := by
  classical
  cases nonempty_fintype V
  let e : staggeredPhysical Λ N odd ≃ₗ[ℂ]
      ({x : Finset V × (E → ZMod N) // SatisfiesGauss Λ N odd x} → ℂ) :=
    { toFun := fun ψ x ↦ ψ.1 x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun φ ↦ ⟨fun x ↦ if h : SatisfiesGauss Λ N odd x then φ ⟨x, h⟩ else 0,
        mem_staggeredPhysical.2 fun x hx ↦ dite_eq_right hx⟩
      left_inv := fun ψ ↦ Subtype.ext <| funext fun x ↦ by
        by_cases h : SatisfiesGauss Λ N odd x
        · simp [h]
        · simp [h, mem_staggeredPhysical.1 ψ.2 x h]
      right_inv := fun φ ↦ funext fun x ↦ by simp [x.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

variable [Fintype V]

private lemma sum_staggeredCharge (s : Finset V) :
    ∑ v, staggeredCharge odd s v = (#s : ℤ) - #odd := by
  simp [staggeredCharge, sum_sub_distrib]

/-- **The dimension of the physical space**: `D N^V = N^{E+1} Σ_r binom(V, V/2 + r N)`.
Source: arXiv:2607.14861, Appendix `app:number_physical_states`, where it is derived from a
character formula. -/
theorem finrank_staggeredPhysical_mul [Nonempty V] (hΛ : ∀ x y, Nonempty (Λ.Path x y)) {m : ℕ}
    (hV : Fintype.card V = 2 * m) (hodd : #odd = m) :
    Module.finrank ℂ (staggeredPhysical Λ N odd) * N ^ Fintype.card V =
      N ^ (Fintype.card E + 1) * wrappedCentralBinomial N m := by
  classical
  have hs (s : Finset V) :
      Nat.card {l : E → ZMod N // SatisfiesGauss Λ N odd (s, l)} * N ^ Fintype.card V =
        if #s ≡ m [MOD N] then N ^ (Fintype.card E + 1) else 0 := by
    have hsum : ∑ v, (staggeredCharge odd s v : ZMod N) = (#s : ZMod N) - (m : ZMod N) := by
      rw [← Int.cast_sum, sum_staggeredCharge, hodd]; push_cast; rfl
    split_ifs with h
    · have h0 : ∑ v, (staggeredCharge odd s v : ZMod N) = 0 := by
        rw [hsum, (ZMod.natCast_eq_natCast_iff _ _ _).2 h, sub_self]
      have h1 := Lattice.card_divergence_eq_mul hΛ h0
      rw [Nat.card_zmod] at h1
      exact h1
    · have : IsEmpty {l : E → ZMod N // SatisfiesGauss Λ N odd (s, l)} := ⟨fun l ↦ h <| by
        have h1 := Lattice.sum_divergence (Λ := Λ) l.1
        rw [sum_congr rfl fun v _ ↦ l.2 v, hsum, sub_eq_zero] at h1
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h1⟩
      rw [Nat.card_of_isEmpty, zero_mul]
  have hsplit : Nat.card {x : Finset V × (E → ZMod N) // SatisfiesGauss Λ N odd x} =
      ∑ s : Finset V, Nat.card {l : E → ZMod N // SatisfiesGauss Λ N odd (s, l)} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      (Equiv.subtypeProdEquivSigmaSubtype fun s l ↦ SatisfiesGauss Λ N odd (s, l))
  rw [finrank_staggeredPhysical, hsplit, sum_mul, sum_congr rfl fun s _ ↦ hs s, ← powerset_univ,
    sum_powerset_apply_card fun j ↦ if j ≡ m [MOD N] then N ^ (Fintype.card E + 1) else 0,
    card_univ, hV, wrappedCentralBinomial, sum_filter, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [mul_comm]

/-- **The dimension of the physical space is not a power of two** for the gauge group `ℤ_N`,
`N = 2^{η+2}`, on a connected lattice with more than two sites, half of them odd.
Source: conjectured in arXiv:2607.14861, Appendix `app:number_physical_states`, for the
hypercubic torus. -/
theorem finrank_staggeredPhysical_ne_two_pow {η : ℕ} {Λ : Lattice V E} {odd : Finset V}
    (hΛ : ∀ x y, Nonempty (Λ.Path x y)) (hodd : Fintype.card V = 2 * #odd)
    (hV : 2 < Fintype.card V) (K : ℕ) :
    Module.finrank ℂ (staggeredPhysical Λ (2 ^ (η + 2)) odd) ≠ 2 ^ K := by
  intro h
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 := finrank_staggeredPhysical_mul (N := 2 ^ (η + 2)) hΛ hodd rfl
  rw [h, ← pow_mul, ← pow_mul, ← pow_add] at h1
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h1.symm)
  exact wrappedCentralBinomial_ne_two_pow η (by omega) k hk

end Physical

/-! ### The hypercubic torus -/

section Torus

variable {L d : ℕ} [NeZero L]

/-- The hypercubic torus is connected. -/
theorem hypercubicTorus_connected (x y : Fin d → ZMod L) :
    Nonempty ((hypercubicTorus L d).Path x y) := by
  let H : AddSubmonoid (Fin d → ZMod L) :=
    { carrier := {z | ∀ x, Nonempty ((hypercubicTorus L d).Path x (x + z))}
      zero_mem' := fun x ↦ by rw [add_zero]; exact ⟨.nil x⟩
      add_mem' := fun {z w} hz hw x ↦ by
        rw [← add_assoc]
        exact ⟨(hz x).some.append (hw (x + z)).some⟩ }
  have hH (μ : Fin d) : Pi.single μ (1 : ZMod L) ∈ H := fun x ↦
    ⟨.forward (Λ := hypercubicTorus L d) (x, μ) (.nil _)⟩
  have hy : y - x ∈ H := by
    rw [← univ_sum_single (y - x)]
    refine sum_mem fun μ _ ↦ ?_
    have h := H.nsmul_mem (hH μ) ((y - x) μ).val
    rwa [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at h
  simpa using hy x

/-- Half of the sites of the hypercubic torus of even size are odd. -/
theorem card_hypercubicTorus_eq_two_mul (hL : 2 ∣ L) (hd : 0 < d) :
    Fintype.card (Fin d → ZMod L) = 2 * #{x | hypercubicParity (d := d) hL x = 1} := by
  have h : #{x | hypercubicParity (d := d) hL x = 1} =
      #{x | ¬ hypercubicParity (d := d) hL x = 1} := by
    refine card_equiv (Equiv.addRight (Pi.single ⟨0, hd⟩ 1)) fun x ↦ ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, hypercubicParity_add,
      hypercubicParity_single]
    generalize hypercubicParity hL x = a
    revert a
    decide
  rw [two_mul]
  nth_rewrite 2 [h]
  rw [card_filter_add_card_filter_not, card_univ]

/-- **The conjecture of Turco, Spagnoli and Roggero**: on the periodic hypercubic lattice of even
size `L` in `d` dimensions, for the gauge group `ℤ_N` with `N = 2^{η+2}`, the dimension of the
physical space is a power of two only for `V = L^d = 2`.
Source: arXiv:2607.14861, Appendix `app:number_physical_states`. -/
theorem finrank_staggeredPhysical_hypercubicTorus_ne_two_pow (hL : 2 ∣ L) (hV : 2 < L ^ d)
    (η K : ℕ) :
    Module.finrank ℂ (staggeredPhysical (hypercubicTorus L d) (2 ^ (η + 2))
      {x | hypercubicParity hL x = 1}) ≠ 2 ^ K := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hV
  exact finrank_staggeredPhysical_ne_two_pow hypercubicTorus_connected
    (card_hypercubicTorus_eq_two_mul hL hd) (by simpa [ZMod.card] using hV) K

end Torus

end LGT
