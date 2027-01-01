/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Net.DoubletContraction
import LGTLean.Realization.Boson
import LGTLean.Realization.FermionCharge
import LGTLean.Realization.FermionFockBasis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# `SU(2)` fermions hopping over prepotential links

In the simulation scheme of Zohar, Cirac and Reznik for the `SU(2)` theory in one dimension a link
carries four bosonic modes, `a₁, a₂` at its left and `b₁, b₂` at its right end, and a vertex a
doublet of fermions `ψ`. With `N_L = a†₁a₁ + a†₂a₂`, `N_R = b†₁b₁ + b†₂b₂` and the matrices
`W_L = [[a†₁, -a₂], [a†₂, a₁]]`, `W_R = [[b†₁, b†₂], [-b₂, b₁]]`, the link variable is
`U = (N_L + 1)^{-1/2} W_L W_R (N_R + 1)^{-1/2}`, and the flux of a link is `j = N_L/2 = N_R/2`.

This file defines, on an arbitrary finite lattice and for an arbitrary function `p` of the number of
bosons, the hopping Hamiltonian

`T_p = Σ_f (ψ†_{src f} p(N_L) W_L W_R p(N_R) ψ_{dst f} + h.c.)`.

For `p(N) = (N + 1)^{-1/2}` it is the hopping `Σ (ψ† U ψ + h.c.)` of Kogut and Susskind, and for
`p = 1` the hopping `Σ (ψ† √(N_L + 1) U √(N_R + 1) ψ + h.c.)` obtained in the simulation
(`LGT.PrepotentialLattice.link_one`). It proves the Gauss law: every `T_p` commutes with the
generators `ψ†_v M ψ_v + Σ_{dst f = v} b†_f M b_f - Σ_{src f = v} a†_f Mᵀ a_f` for traceless `M`.
The comparison of the two Hamiltonians is in `LGTLean/Models/SU2Prepotential/FluxBound.lean`.

Source: arXiv:1211.2241, equations `algebras1`, `angmom` and the definitions of `U_L`, `U_R`
(lines 84–175), `ints` and the definition of `H_β` (lines 234–303).

## Main definitions

* `LGT.PrepotentialLattice.hopping` — the hopping Hamiltonian `T_p`.
* `LGT.PrepotentialLattice.gauss` — the generators of the gauge transformations of a vertex.
* `LGT.PrepotentialLattice.comp` — the components of a state in the occupation basis of the bosons.

## Main results

* `LGT.PrepotentialLattice.link_one` — `W_L W_R = √(N_L + 1) U √(N_R + 1)`.
* `LGT.PrepotentialLattice.commute_gauss_hopping` — **the Gauss law is conserved**.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PrepotentialLattice

open Boson FermionFock

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The bosonic modes: a link, its left (`false`) or right (`true`) end, and a colour. -/
abbrev Mode (E : Type*) : Type _ := E × Bool × Fin 2

/-- The states: bosons on the links and two-colour fermions on the vertices. -/
abbrev State (V E : Type*) : Type _ :=
  Boson.Fock (Mode E) ⊗[ℂ] FermionFock.Fock (V × Fin 2)

variable (V E) in
/-- An operator of the bosons. -/
def bos : Module.End ℂ (Boson.Fock (Mode E)) →ₐ[ℂ] Module.End ℂ (State V E) :=
  Module.End.rTensorAlgHom ℂ (Boson.Fock (Mode E)) (FermionFock.Fock (V × Fin 2))

variable (V E) in
/-- An operator of the fermions. -/
def fer : Module.End ℂ (FermionFock.Fock (V × Fin 2)) →ₐ[ℂ] Module.End ℂ (State V E) :=
  Module.End.lTensorAlgHom ℂ (FermionFock.Fock (V × Fin 2)) (Boson.Fock (Mode E))

omit [DecidableEq V] [DecidableEq E] in
theorem commute_bos_fer (X : Module.End ℂ (Boson.Fock (Mode E)))
    (Y : Module.End ℂ (FermionFock.Fock (V × Fin 2))) : Commute (bos V E X) (fer V E Y) := by
  change LinearMap.rTensor _ X ∘ₗ LinearMap.lTensor _ Y =
    LinearMap.lTensor _ Y ∘ₗ LinearMap.rTensor _ X
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-! ### The components of a state -/

variable (V) in
/-- The fermionic component of a state at the occupation numbers `n` of the bosons. -/
def comp (n : Mode E → ℕ) : State V E →ₗ[ℂ] FermionFock.Fock (V × Fin 2) :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ LinearMap.rTensor _ (FunLike.evalLinearMap ℂ (Boson.Fock (Mode E)) n)

omit [DecidableEq V] [DecidableEq E] in
@[simp]
theorem comp_tmul (n : Mode E → ℕ) (φ : Boson.Fock (Mode E))
    (F : FermionFock.Fock (V × Fin 2)) : comp V n (φ ⊗ₜ F) = φ n • F := by
  simp [comp, FunLike.evalLinearMap_apply]

omit [DecidableEq V] [DecidableEq E] in
/-- A state is determined by its components. -/
theorem ext_comp {Ψ Φ : State V E} (h : ∀ n, comp V n Ψ = comp V n Φ) : Ψ = Φ := by
  classical
  refine (TensorProduct.finsuppScalarLeft ℂ (FermionFock.Fock (V × Fin 2))
    (Mode E → ℕ)).injective (Finsupp.ext fun n ↦ ?_)
  have key : ∀ X : State V E, TensorProduct.finsuppScalarLeft ℂ
      (FermionFock.Fock (V × Fin 2)) (Mode E → ℕ) X n = comp V n X := by
    intro X
    induction X using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul φ F => simp [TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  rw [key, key, h]

omit [DecidableEq V] [DecidableEq E] in
theorem comp_fer (n : Mode E → ℕ) (Y : Module.End ℂ (FermionFock.Fock (V × Fin 2)))
    (Ψ : State V E) : comp V n (fer V E Y Ψ) = Y (comp V n Ψ) := by
  induction Ψ using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul φ F =>
    change comp V n (φ ⊗ₜ Y F) = _
    simp

omit [DecidableEq V] [DecidableEq E] in
theorem comp_bos_diagEnd (n : Mode E → ℕ) (g : (Mode E → ℕ) → ℂ) (Ψ : State V E) :
    comp V n (bos V E (diagEnd g) Ψ) = g n • comp V n Ψ := by
  induction Ψ using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul φ F =>
    change comp V n (diagEnd g φ ⊗ₜ F) = _
    simp [diagEnd_apply, mul_smul]

omit [DecidableEq V] in
theorem comp_bos_cr (n : Mode E → ℕ) (i : Mode E) (Ψ : State V E) :
    comp V n (bos V E (cr i) Ψ) = Boson.sq (n i) • comp V (n - e i) Ψ := by
  induction Ψ using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul φ F =>
    change comp V n (cr i φ ⊗ₜ F) = _
    simp [cr_apply, mul_smul]

omit [DecidableEq V] in
theorem comp_bos_an (n : Mode E → ℕ) (i : Mode E) (Ψ : State V E) :
    comp V n (bos V E (an i) Ψ) = Boson.sq (n i + 1) • comp V (n + e i) Ψ := by
  induction Ψ using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul φ F =>
    change comp V n (an i φ ⊗ₜ F) = _
    simp [an_apply, mul_smul]

/-! ### The link operators and the hopping terms -/

/-- The number of bosons at an end of a link: `N_L` for `s = false`, `N_R` for `s = true`. It is
`2j`. -/
def endNumber (f : E) (s : Bool) (n : Mode E → ℕ) : ℕ :=
  n (f, s, 0) + n (f, s, 1)

/-- `W_L = [[a†₁, -a₂], [a†₂, a₁]]`. -/
def WL (f : E) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Boson.Fock (Mode E))) :=
  !![cr (f, false, 0), -an (f, false, 1); cr (f, false, 1), an (f, false, 0)]

/-- `W_R = [[b†₁, b†₂], [-b₂, b₁]]`. -/
def WR (f : E) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Boson.Fock (Mode E))) :=
  !![cr (f, true, 0), cr (f, true, 1); -an (f, true, 1), an (f, true, 0)]

/-- `W_L†`. -/
def WLdag (f : E) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Boson.Fock (Mode E))) :=
  !![an (f, false, 0), an (f, false, 1); -cr (f, false, 1), cr (f, false, 0)]

/-- `W_R†`. -/
def WRdag (f : E) : Matrix (Fin 2) (Fin 2) (Module.End ℂ (Boson.Fock (Mode E))) :=
  !![an (f, true, 0), -cr (f, true, 1); an (f, true, 1), cr (f, true, 0)]

/-- The function `p` of the number of bosons at an end of a link. -/
def weight (p : ℕ → ℂ) (f : E) (s : Bool) : Module.End ℂ (Boson.Fock (Mode E)) :=
  diagEnd fun n ↦ p (endNumber f s n)

/-- The link operator `p(N_L) W_L W_R p(N_R)`. -/
def link (p : ℕ → ℂ) (f : E) (i j : Fin 2) : Module.End ℂ (Boson.Fock (Mode E)) :=
  weight p f false * (WL f * WR f) i j * weight p f true

/-- `(N + 1)^{-1/2}`, the weight of the link variable `U = U_L U_R`. -/
def invSqrt (N : ℕ) : ℂ :=
  (Boson.sq (N + 1))⁻¹

/-- **The link operator of the simulation is `√(N_L + 1) U √(N_R + 1)`**, with `U` the link
variable. Source: arXiv:1211.2241, the Hamiltonian `H_f` of line 302. -/
theorem link_one (f : E) (i j : Fin 2) :
    link (fun _ ↦ 1) f i j = weight (fun N ↦ Boson.sq (N + 1)) f false * link invSqrt f i j *
      weight (fun N ↦ Boson.sq (N + 1)) f true := by
  have h (s : Bool) : weight (fun N ↦ Boson.sq (N + 1)) f s * weight invSqrt f s = 1 := by
    rw [weight, weight, diagEnd_mul, ← diagEnd_one]
    congr 1
    funext n
    exact mul_inv_cancel₀ (sq_ne_zero (Nat.succ_ne_zero _))
  have h' (s : Bool) : weight invSqrt f s * weight (fun N ↦ Boson.sq (N + 1)) f s = 1 := by
    rw [weight, weight, diagEnd_mul, ← diagEnd_one]
    congr 1
    funext n
    exact inv_mul_cancel₀ (sq_ne_zero (Nat.succ_ne_zero _))
  have h1 (s : Bool) : weight (fun _ ↦ 1) f s = 1 := diagEnd_one
  rw [link, link, h1, h1, one_mul, mul_one, mul_assoc, mul_assoc, h' true, mul_one, ← mul_assoc,
    h false, one_mul]

/-- The adjoint link operator `p(N_R) W_R† W_L† p(N_L)`. -/
def linkDag (p : ℕ → ℂ) (f : E) (i j : Fin 2) : Module.End ℂ (Boson.Fock (Mode E)) :=
  weight p f true * (WRdag f * WLdag f) i j * weight p f false

variable (Λ : Lattice V E)

/-- The hopping term of a link, `ψ†_x p(N_L) W p(N_R) ψ_y + h.c.` for a link from `x` to `y`. -/
def hop (p : ℕ → ℂ) (f : E) : Module.End ℂ (State V E) :=
  ∑ i, ∑ j, (fer V E (cdag (Λ.src f, i)) * bos V E (link p f i j) * fer V E (c (Λ.dst f, j)) +
    fer V E (cdag (Λ.dst f, i)) * bos V E (linkDag p f i j) * fer V E (c (Λ.src f, j)))

/-- The hopping Hamiltonian, the sum of the hopping terms of the links. -/
def hopping [Fintype E] (p : ℕ → ℂ) : Module.End ℂ (State V E) :=
  ∑ f, hop Λ p f

/-! ### The Gauss law -/

/-- The matrix `M` on the colours of the vertex `v`. -/
def siteMat (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V × Fin 2) (V × Fin 2) ℂ :=
  fun x y ↦ if x.1 = v ∧ y.1 = v then M x.2 y.2 else 0

/-- The bosonic part of the Gauss law at the vertex `v`. -/
def gaussBos [Fintype E] (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (Boson.Fock (Mode E)) :=
  ∑ f, ((if Λ.dst f = v then bilin (fun i ↦ (f, true, i)) M else 0) +
    if Λ.src f = v then bilin (fun i ↦ (f, false, i)) (-Mᵀ) else 0)

/-- **The generator of the gauge transformations at a vertex**, `Q(M) + R(M) - L(M)`. -/
def gauss [Fintype V] [Fintype E] (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Module.End ℂ (State V E) :=
  fer V E (oneBody (siteMat v M)) + bos V E (gaussBos Λ v M)

section Commutators

variable [Fintype E] (v : V) (M : Matrix (Fin 2) (Fin 2) ℂ)

omit [DecidableEq E] [Fintype E] in
theorem mode_injective (f : E) (s : Bool) :
    Function.Injective fun i : Fin 2 ↦ ((f, s, i) : Mode E) := fun i j h ↦ by simpa using h

omit [DecidableEq E] [Fintype E] in
/-- A commutator, read as a rule for moving `A` past `X`. -/
theorem mul_eq_add_of_comm {A X R : Module.End ℂ (Boson.Fock (Mode E))}
    (h : A * X - X * A = R) : A * X = X * A + R := by
  subst h
  exact (add_sub_cancel (X * A) (A * X)).symm

/-- The commutator of the bosonic part of the Gauss law, link by link. -/
theorem gaussBos_mul_of (X : Module.End ℂ (Boson.Fock (Mode E)))
    (R L : E → Module.End ℂ (Boson.Fock (Mode E)))
    (hR : ∀ f, bilin (fun i ↦ (f, true, i)) M * X = X * bilin (fun i ↦ (f, true, i)) M + R f)
    (hL : ∀ f, bilin (fun i ↦ (f, false, i)) (-Mᵀ) * X =
      X * bilin (fun i ↦ (f, false, i)) (-Mᵀ) + L f) :
    gaussBos Λ v M * X = X * gaussBos Λ v M +
      ∑ f, ((if Λ.dst f = v then R f else 0) + if Λ.src f = v then L f else 0) := by
  rw [gaussBos, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> simp only [add_mul, mul_add, hR, hL, zero_mul, mul_zero, add_zero, zero_add]
  exact add_add_add_comm _ _ _ _

theorem gaussBos_cr_right (f : E) (k : Fin 2) :
    gaussBos Λ v M * cr (f, true, k) = cr (f, true, k) * gaussBos Λ v M +
      if Λ.dst f = v then ∑ i, M i k • cr (f, true, i) else 0 := by
  rw [gaussBos_mul_of Λ v M _
    (fun g ↦ if g = f then ∑ i, M i k • cr (f, true, i) else 0) (fun _ ↦ 0)
    (fun g ↦ ?_) (fun g ↦ mul_eq_add_of_comm (bilin_comm_cr_other _ _ fun i ↦ by simp))]
  · rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp
  · refine mul_eq_add_of_comm ?_
    split_ifs with h
    · subst h
      exact bilin_comm_cr (mode_injective g true) _ _
    · exact bilin_comm_cr_other _ _ (by simp [h])

theorem gaussBos_cr_left (f : E) (k : Fin 2) :
    gaussBos Λ v M * cr (f, false, k) = cr (f, false, k) * gaussBos Λ v M +
      if Λ.src f = v then ∑ i, (-M k i) • cr (f, false, i) else 0 := by
  rw [gaussBos_mul_of Λ v M _ (fun _ ↦ 0)
    (fun g ↦ if g = f then ∑ i, (-M k i) • cr (f, false, i) else 0)
    (fun g ↦ mul_eq_add_of_comm (bilin_comm_cr_other _ _ fun i ↦ by simp)) (fun g ↦ ?_)]
  · rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp
  · refine mul_eq_add_of_comm ?_
    split_ifs with h
    · subst h
      exact bilin_comm_cr (mode_injective g false) _ _
    · exact bilin_comm_cr_other _ _ (by simp [h])

theorem gaussBos_an_right (f : E) (k : Fin 2) :
    gaussBos Λ v M * an (f, true, k) = an (f, true, k) * gaussBos Λ v M +
      if Λ.dst f = v then ∑ i, (-M k i) • an (f, true, i) else 0 := by
  rw [gaussBos_mul_of Λ v M _
    (fun g ↦ if g = f then ∑ i, (-M k i) • an (f, true, i) else 0) (fun _ ↦ 0)
    (fun g ↦ ?_) (fun g ↦ mul_eq_add_of_comm (bilin_comm_an_other _ _ fun i ↦ by simp))]
  · rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp
  · refine mul_eq_add_of_comm ?_
    split_ifs with h
    · subst h
      refine (bilin_comm_an (mode_injective g true) _ _).trans ?_
      refine LinearMap.ext fun x ↦ ?_
      simp only [Fin.sum_univ_two, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    · exact bilin_comm_an_other _ _ (by simp [h])

theorem gaussBos_an_left (f : E) (k : Fin 2) :
    gaussBos Λ v M * an (f, false, k) = an (f, false, k) * gaussBos Λ v M +
      if Λ.src f = v then ∑ i, M i k • an (f, false, i) else 0 := by
  rw [gaussBos_mul_of Λ v M _ (fun _ ↦ 0)
    (fun g ↦ if g = f then ∑ i, M i k • an (f, false, i) else 0)
    (fun g ↦ mul_eq_add_of_comm (bilin_comm_an_other _ _ fun i ↦ by simp)) (fun g ↦ ?_)]
  · rw [Finset.sum_eq_single f (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp
  · refine mul_eq_add_of_comm ?_
    split_ifs with h
    · subst h
      refine (bilin_comm_an (mode_injective g false) _ _).trans ?_
      refine LinearMap.ext fun x ↦ ?_
      simp only [Fin.sum_univ_two, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply]
      module
    · exact bilin_comm_an_other _ _ (by simp [h])

omit [Fintype E] in
theorem endNumber_move (f g : E) (s t : Bool) (i j : Fin 2) (n : Mode E → ℕ)
    (hn : n (g, t, j) ≠ 0) :
    endNumber f s (n - e (g, t, j) + e (g, t, i)) = endNumber f s n := by
  simp only [endNumber, Pi.add_apply, Pi.sub_apply, e, Pi.single_apply, Prod.mk.injEq]
  by_cases h : f = g ∧ s = t
  · obtain ⟨rfl, rfl⟩ := h
    fin_cases i <;> fin_cases j <;> simp at hn ⊢ <;> omega
  · have h' : ∀ k l, ¬ (f = g ∧ s = t ∧ k = l) := fun (k l : Fin 2) hk ↦ h ⟨hk.1, hk.2.1⟩
    simp [h']

theorem commute_gaussBos_weight (p : ℕ → ℂ) (f : E) (s : Bool) :
    Commute (gaussBos Λ v M) (weight p f s) := by
  have h := gaussBos_mul_of Λ v M (weight p f s) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun g ↦ mul_eq_add_of_comm (bilin_comm_diagEnd _ _ _
      fun i j n hn ↦ by rw [endNumber_move f g s _ i j n hn]))
    (fun g ↦ mul_eq_add_of_comm (bilin_comm_diagEnd _ _ _
      fun i j n hn ↦ by rw [endNumber_move f g s _ i j n hn]))
  simpa [commute_iff_eq] using h

variable [Fintype V]

omit [DecidableEq E] [Fintype E] in
theorem oneBody_site_cdag (w : V) (k : Fin 2) :
    oneBody (siteMat v M) * cdag (w, k) = cdag (w, k) * oneBody (siteMat v M) +
      if w = v then ∑ i, M i k • cdag (v, i) else 0 := by
  rw [oneBody_mul_cdag, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · by_cases h : w = v <;> simp [siteMat, h]
  · intro x _ hx
    simp [siteMat, hx]
  · simp

omit [DecidableEq E] [Fintype E] in
theorem oneBody_site_c (w : V) (k : Fin 2) :
    oneBody (siteMat v M) * c (w, k) = c (w, k) * oneBody (siteMat v M) +
      if w = v then ∑ i, (-M k i) • c (v, i) else 0 := by
  rw [oneBody_mul_c, sub_eq_add_neg, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · by_cases h : w = v
    · refine LinearMap.ext fun x ↦ ?_
      simp only [siteMat, h, and_true, ite_true, Fin.sum_univ_two, LinearMap.neg_apply,
        LinearMap.add_apply, LinearMap.smul_apply]
      module
    · simp [siteMat, h]
  · intro x _ hx
    simp [siteMat, hx]
  · simp

end Commutators

/-- The entries of the link operator. -/
theorem link_apply (p : ℕ → ℂ) (f : E) (i j : Fin 2) :
    link p f i j = weight p f false * (cr (f, false, i) * cr (f, true, j)) * weight p f true +
      (if i = j then (1 : ℂ) else -1) •
        (weight p f false * (an (f, false, 1 - i) * an (f, true, 1 - j)) * weight p f true) := by
  rw [link, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
  congr 2
  fin_cases i <;> fin_cases j <;> refine LinearMap.ext fun x ↦ ?_ <;>
    simp [WL, WR, Matrix.mul_apply, Fin.sum_univ_two, mul_apply_eq_comp]

/-- The entries of the adjoint link operator. -/
theorem linkDag_apply (p : ℕ → ℂ) (f : E) (i j : Fin 2) :
    linkDag p f i j = weight p f true * (an (f, true, i) * an (f, false, j)) * weight p f false +
      (if i = j then (1 : ℂ) else -1) •
        (weight p f true * (cr (f, true, 1 - i) * cr (f, false, 1 - j)) * weight p f false) := by
  rw [linkDag, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
  congr 2
  fin_cases i <;> fin_cases j <;> refine LinearMap.ext fun x ↦ ?_ <;>
    simp [WLdag, WRdag, Matrix.mul_apply, Fin.sum_univ_two, mul_apply_eq_comp]

/-- The hopping term as contractions at the two ends of the link. -/
theorem hop_eq (p : ℕ → ℂ) (f : E) :
    hop Λ p f = bos V E (weight p f false) *
        ((∑ k, bos V E (cr (f, false, k)) * fer V E (cdag (Λ.src f, k))) *
            (∑ k, bos V E (cr (f, true, k)) * fer V E (c (Λ.dst f, k))) +
          (bos V E (an (f, false, 0)) * fer V E (cdag (Λ.src f, 1)) +
              (-1 : ℂ) • (bos V E (an (f, false, 1)) * fer V E (cdag (Λ.src f, 0)))) *
            (bos V E (an (f, true, 0)) * fer V E (c (Λ.dst f, 1)) +
              (-1 : ℂ) • (bos V E (an (f, true, 1)) * fer V E (c (Λ.dst f, 0))))) *
        bos V E (weight p f true) +
      bos V E (weight p f true) *
        ((∑ k, bos V E (an (f, true, k)) * fer V E (cdag (Λ.dst f, k))) *
            (∑ k, bos V E (an (f, false, k)) * fer V E (c (Λ.src f, k))) +
          (bos V E (cr (f, true, 0)) * fer V E (cdag (Λ.dst f, 1)) +
              (-1 : ℂ) • (bos V E (cr (f, true, 1)) * fer V E (cdag (Λ.dst f, 0)))) *
            (bos V E (cr (f, false, 0)) * fer V E (c (Λ.src f, 1)) +
              (-1 : ℂ) • (bos V E (cr (f, false, 1)) * fer V E (c (Λ.src f, 0))))) *
        bos V E (weight p f false) := by
  have key (X X' : Module.End ℂ (Boson.Fock (Mode E)))
      (Y Y' : Module.End ℂ (FermionFock.Fock (V × Fin 2)))
      (S S' : Module.End ℂ (Boson.Fock (Mode E))) :
      fer V E Y * bos V E (S * (X * X') * S') * fer V E Y' =
        bos V E S * (bos V E X * fer V E Y * (bos V E X' * fer V E Y')) * bos V E S' := by
    rw [map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, (commute_bos_fer S Y).symm.eq]
    simp only [mul_assoc]
    rw [← mul_assoc (fer V E Y) (bos V E X), (commute_bos_fer X Y).symm.eq,
      (commute_bos_fer S' Y').eq]
    simp only [mul_assoc]
  simp only [hop, link_apply, linkDag_apply, map_add, map_smul, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, key, Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero,
    ite_false, sub_zero, sub_self, one_smul]
  module

/-! ### Gauge invariance -/

section GaugeInvariance

variable [Fintype V] [Fintype E] (v : V) {M : Matrix (Fin 2) (Fin 2) ℂ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaussFer_bos {X : Module.End ℂ (Boson.Fock (Mode E))}
    (K : Module.End ℂ (FermionFock.Fock (V × Fin 2))) (B : Module.End ℂ (Boson.Fock (Mode E)))
    {R : Module.End ℂ (Boson.Fock (Mode E))} (h : B * X = X * B + R) :
    (fer V E K + bos V E B) * bos V E X = bos V E X * (fer V E K + bos V E B) + bos V E R := by
  rw [add_mul, mul_add, ← map_mul, h, map_add, map_mul, (commute_bos_fer X K).eq, add_assoc]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaussFer_fer {Y : Module.End ℂ (FermionFock.Fock (V × Fin 2))}
    (K : Module.End ℂ (FermionFock.Fock (V × Fin 2))) (B : Module.End ℂ (Boson.Fock (Mode E)))
    {R : Module.End ℂ (FermionFock.Fock (V × Fin 2))} (h : K * Y = Y * K + R) :
    (fer V E K + bos V E B) * fer V E Y = fer V E Y * (fer V E K + bos V E B) + fer V E R := by
  rw [add_mul, mul_add, ← map_mul, h, map_add, map_mul, (commute_bos_fer B Y).eq, add_right_comm]

/-- **The hopping terms are gauge invariant.** -/
theorem commute_gauss_hop (hM : M 1 1 = -M 0 0) (p : ℕ → ℂ) (f : E) :
    Commute (gauss Λ v M) (hop Λ p f) := by
  have hw (s : Bool) : Commute (gauss Λ v M) (bos V E (weight p f s)) := by
    have := gaussFer_bos (V := V) (oneBody (siteMat v M)) (gaussBos Λ v M) (R := 0)
      (X := weight p f s) (by rw [add_zero]; exact commute_gaussBos_weight Λ v M p f s)
    rw [map_zero, add_zero] at this
    exact this
  have hif (P : Prop) [Decidable P] (z : ℂ) (Z : Module.End ℂ (State V E)) :
      (if P then z else 0) • Z = if P then z • Z else 0 := by split_ifs <;> simp
  set Ms : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ if Λ.src f = v then M i j else 0 with hMs
  set Md : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ if Λ.dst f = v then M i j else 0 with hMd
  have hs : Ms 1 1 = -Ms 0 0 := by simp only [hMs]; split_ifs <;> simp [hM]
  have hd : Md 1 1 = -Md 0 0 := by simp only [hMd]; split_ifs <;> simp [hM]
  have hcl (k : Fin 2) := gaussFer_bos (V := V) (oneBody (siteMat v M)) _
    (gaussBos_cr_left Λ v M f k)
  have hcr (k : Fin 2) := gaussFer_bos (V := V) (oneBody (siteMat v M)) _
    (gaussBos_cr_right Λ v M f k)
  have hal (k : Fin 2) := gaussFer_bos (V := V) (oneBody (siteMat v M)) _
    (gaussBos_an_left Λ v M f k)
  have har (k : Fin 2) := gaussFer_bos (V := V) (oneBody (siteMat v M)) _
    (gaussBos_an_right Λ v M f k)
  have hcd (w : V) (k : Fin 2) := gaussFer_fer (E := E) _ (gaussBos Λ v M)
    (oneBody_site_cdag v M w k)
  have hc (w : V) (k : Fin 2) := gaussFer_fer (E := E) _ (gaussBos Λ v M)
    (oneBody_site_c v M w k)
  have hcl' (k : Fin 2) : gauss Λ v M * bos V E (cr (f, false, k)) =
      bos V E (cr (f, false, k)) * gauss Λ v M +
        ∑ i, (-Ms k i) • bos V E (cr (f, false, i)) := by
    refine (hcl k).trans (congrArg _ ?_)
    by_cases h : Λ.src f = v <;> simp [hMs, h, -neg_smul]
  have hcr' (k : Fin 2) : gauss Λ v M * bos V E (cr (f, true, k)) =
      bos V E (cr (f, true, k)) * gauss Λ v M + ∑ i, Md i k • bos V E (cr (f, true, i)) := by
    refine (hcr k).trans (congrArg _ ?_)
    by_cases h : Λ.dst f = v <;> simp [hMd, h, -neg_smul]
  have hal' (k : Fin 2) : gauss Λ v M * bos V E (an (f, false, k)) =
      bos V E (an (f, false, k)) * gauss Λ v M + ∑ i, Ms i k • bos V E (an (f, false, i)) := by
    refine (hal k).trans (congrArg _ ?_)
    by_cases h : Λ.src f = v <;> simp [hMs, h, -neg_smul]
  have har' (k : Fin 2) : gauss Λ v M * bos V E (an (f, true, k)) =
      bos V E (an (f, true, k)) * gauss Λ v M +
        ∑ i, (-Md k i) • bos V E (an (f, true, i)) := by
    refine (har k).trans (congrArg _ ?_)
    by_cases h : Λ.dst f = v <;> simp [hMd, h, -neg_smul]
  have hsd (k : Fin 2) : gauss Λ v M * fer V E (cdag (Λ.src f, k)) =
      fer V E (cdag (Λ.src f, k)) * gauss Λ v M +
        ∑ i, Ms i k • fer V E (cdag (Λ.src f, i)) := by
    refine (hcd (Λ.src f) k).trans (congrArg _ ?_)
    by_cases h : Λ.src f = v <;> simp [hMs, h, -neg_smul]
  have hdd (k : Fin 2) : gauss Λ v M * fer V E (cdag (Λ.dst f, k)) =
      fer V E (cdag (Λ.dst f, k)) * gauss Λ v M +
        ∑ i, Md i k • fer V E (cdag (Λ.dst f, i)) := by
    refine (hcd (Λ.dst f) k).trans (congrArg _ ?_)
    by_cases h : Λ.dst f = v <;> simp [hMd, h, -neg_smul]
  have hsc (k : Fin 2) : gauss Λ v M * fer V E (c (Λ.src f, k)) =
      fer V E (c (Λ.src f, k)) * gauss Λ v M +
        ∑ i, (-Ms k i) • fer V E (c (Λ.src f, i)) := by
    refine (hc (Λ.src f) k).trans (congrArg _ ?_)
    by_cases h : Λ.src f = v <;> simp [hMs, h, -neg_smul]
  have hdc (k : Fin 2) : gauss Λ v M * fer V E (c (Λ.dst f, k)) =
      fer V E (c (Λ.dst f, k)) * gauss Λ v M +
        ∑ i, (-Md k i) • fer V E (c (Λ.dst f, i)) := by
    refine (hc (Λ.dst f) k).trans (congrArg _ ?_)
    by_cases h : Λ.dst f = v <;> simp [hMd, h, -neg_smul]
  rw [hop_eq]
  exact (((hw false).mul_right (((commute_sum_dual_mul hcl' hsd).mul_right
    (commute_sum_mul_dual hcr' hdc)).add_right ((commute_antisymm hs hal' hsd).mul_right
      (commute_antisymm_dual hd har' hdc)))).mul_right (hw true)).add_right
    (((hw true).mul_right (((commute_sum_dual_mul har' hdd).mul_right
      (commute_sum_mul_dual hal' hsc)).add_right ((commute_antisymm hd hcr' hdd).mul_right
        (commute_antisymm_dual hs hcl' hsc)))).mul_right (hw false))

/-- **The hopping Hamiltonian is gauge invariant.** -/
theorem commute_gauss_hopping (hM : M 1 1 = -M 0 0) (p : ℕ → ℂ) :
    Commute (gauss Λ v M) (hopping Λ p) :=
  Commute.sum_right _ _ _ fun f _ ↦ commute_gauss_hop Λ v hM p f

end GaugeInvariance

end PrepotentialLattice

end LGT

end
