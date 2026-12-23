/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CutoffFlux
import LGTLean.Realization.FermionNeutral
import LGTLean.Realization.FermionPairingGauged
import Mathlib.Tactic.DeriveFintype

/-!
# The fiducial states of the fermionic `U(1)` PEPS

At a vertex of a lattice there is one physical fermion `ψ`, and on each leg `α` there are two
virtual fermions `α_±` with the virtual electric field `E_α = α₊†α₊ - α₋†α₋`. The virtual Gauss
operator is `G₀ = Σ_{α out} E_α - Σ_{α in} E_α - s ψ†ψ`, with the staggering sign `s = ±1` of the
vertex. The outgoing legs `O` and the incoming legs `I` are arbitrary finite sets; the square
lattice of the sources has the outgoing legs right and up and the incoming legs left and down.

## The fiducial states

* `LGT.FermionicPEPS.U1.gauss_eq_smul_iff_exists` — the states with `G₀ F = q F` are those created
  by `Σ_n α_n δ ∏ c†` with one free coefficient for every occupation of charge `q`; for `q = 0`
  these operators have even parity.
* `LGT.FermionicPEPS.U1.gauss_fiducial_iff` — on the square lattice, a state
  `exp(Σ T̂_{ij} α_i† α_j†) |Ω⟩` satisfies `G₀ F = q F` if and only if `q = 0` and
  `F = exp(Σ T_{ij} a_i† b_j†) |Ω⟩` on an even vertex, `exp(Σ T_{ij} b_i† a_j†) |Ω⟩` on an odd one,
  for a unique `5 × 4` matrix `T`. This is Statement `th:gauss` with its converse.

**Local fix (Gaussian states with vacuum amplitude):** the source says that the most general
fiducial state, which is Gaussian, has the form `exp(Σ T̂_{ij} α_i† α_j†) |Ω⟩` (line 129). This is
the general *even* Gaussian state with nonzero vacuum amplitude: a pair `a_1† b_1† |Ω⟩` is Gaussian
and satisfies the Gauss law with `q = 0`, a pair `b_1† b_2† |Ω⟩` has `q = 2`, and neither is an
exponential (`LGT.FermionicPEPS.U1.cdag_cdag_ne_gaussianState`,
`LGT.FermionicPEPS.U1.gauss_cdag_cdag`). The Statement is proved for the states of the form
`exp(Σ T̂ α† α†) |Ω⟩`, as in line 299 of the source. See
`docs/paper-gaps/zbwc15_gaussian_vacuum.tex`.

## Gauging

The outgoing links carry an electric flux, on finitely supported wave functions of `O → ℤ`. The
replacement `reps` multiplies the creation operators `r_±†`, `u_±†` of the outgoing legs by the
raising and lowering operators `Σ_±` of the flux. The weights of these operators are arbitrary, so
the untruncated link (all weights one) and the truncated ones (weights zero at the boundary of the
allowed fluxes) are both covered; no commutation of `Σ_+` with `Σ_-` is used.

* `LGT.FermionicPEPS.U1.transform_outgoing`, `LGT.FermionicPEPS.U1.transform_incoming` —
  properties ii, iii and i of Statement `lemma:local` for the gauged operator `A_b`.
* `LGT.FermionicPEPS.U1.outgoing_gaugedState`, `LGT.FermionicPEPS.U1.incoming_gaugedState` —
  conditions II, III and I for the state `|F_b⟩`.
* `LGT.FermionicPEPS.U1.transform_gaussUnit`, `LGT.FermionicPEPS.U1.gaussUnit_gaugedState` — the
  Gauss transformation at the vertex fixes `A_b` and `|F_b⟩`.

That these conditions imply the Gauss law of the state of a whole lattice, after the projection of
the virtual fermions on the bonds, is not treated here. The transformations are stated for every
`z ∈ ℂˣ`; the group `U(1)` is the case `z = e^{iφ}`.

Sources: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 114–137, 268–337
(Statement `th:gauss`) and 1343–1467 (Statement `lemma:local` and `reps`); Zohar and Burrello,
arXiv:1511.08426, `GIPEPS.tex`, lines 630–683 (`AFermU1`).
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock

/-! ### The modes at a vertex -/

/-- **The fermionic modes at a vertex** with outgoing legs `O` and incoming legs `I`: the physical
mode `ψ` and the virtual modes `α_±` of every leg. Source: arXiv:1507.08837, lines 122–128. -/
inductive Mode (O I : Type*)
  /-- The physical mode `ψ`. -/
  | psi : Mode O I
  /-- The virtual mode `α_σ` of the outgoing leg `α`. -/
  | out : O → ℤˣ → Mode O I
  /-- The virtual mode `α_σ` of the incoming leg `α`. -/
  | inc : I → ℤˣ → Mode O I
  deriving DecidableEq, Fintype

namespace U1

variable {O I : Type*}

/-- **The charge of a mode** under the virtual Gauss operator: `σ` for the mode `α_σ` of an
outgoing leg, `-σ` for an incoming leg, `-s` for the physical mode. The modes of charge `-1` are
the negative modes of the source and those of charge `+1` the positive ones. Source:
arXiv:1507.08837, lines 292–296. -/
def weight (s : ℤˣ) : Mode O I → ℤˣ
  | .psi => -s
  | .out _ σ => σ
  | .inc _ σ => -σ

variable [DecidableEq O] [DecidableEq I]

/-- **The virtual electric field** `E_α = α₊† α₊ - α₋† α₋` of the leg with modes `α_±`. Source:
arXiv:1507.08837, lines 270–274. -/
def electric (α : ℤˣ → Mode O I) : Module.End ℂ (Fock (Mode O I)) :=
  number (α 1) - number (α (-1))

variable [Fintype O] [Fintype I]

/-- **The virtual Gauss operator** `G₀ = Σ_{α out} E_α - Σ_{α in} E_α - s ψ†ψ`. Source:
arXiv:1507.08837, `fiducialG` (lines 275–284). -/
def gauss (s : ℤˣ) : Module.End ℂ (Fock (Mode O I)) :=
  ∑ o, electric (.out o) - ∑ i, electric (.inc i) - ((s : ℤ) : ℂ) • number .psi

omit [DecidableEq O] [DecidableEq I] in
/-- A sum over the modes at a vertex. -/
theorem sum_mode {M : Type*} [AddCommMonoid M] (f : Mode O I → M) :
    ∑ x, f x = f .psi + (∑ o, ∑ σ, f (.out o σ) + ∑ i, ∑ σ, f (.inc i σ)) := by
  let e : Unit ⊕ ((O × ℤˣ) ⊕ (I × ℤˣ)) ≃ Mode O I :=
    { toFun := fun x ↦ match x with
        | .inl _ => .psi
        | .inr (.inl (o, σ)) => .out o σ
        | .inr (.inr (i, σ)) => .inc i σ
      invFun := fun x ↦ match x with
        | .psi => .inl ()
        | .out o σ => .inr (.inl (o, σ))
        | .inc i σ => .inr (.inr (i, σ))
      left_inv := by rintro (_ | ⟨_ | _⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- The virtual Gauss operator is the charge operator of the weights `weight s`. -/
theorem gauss_eq_chargeOp (s : ℤˣ) :
    gauss s = chargeOp fun x : Mode O I ↦ ((weight s x : ℤ) : ℂ) := by
  have h : (Finset.univ : Finset ℤˣ) = {1, -1} := rfl
  rw [chargeOp, sum_mode]
  simp only [h, Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), weight, gauss, electric,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, neg_neg,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-! ### Gaussian fiducial states on the square lattice

The outgoing legs are `0 = r` and `1 = u`, the incoming legs `0 = l` and `1 = d`. -/

/-- The five modes with the charge of the physical mode, in the order of the source: on an even
vertex (`s = 1`) the negative modes `ψ, l₊, r₋, u₋, d₊`, on an odd one the positive modes
`ψ, l₋, r₊, u₊, d₋`. Source: arXiv:1507.08837, lines 292–296. -/
def sameModes (s : ℤˣ) : Fin 5 → Mode (Fin 2) (Fin 2) :=
  ![.psi, .inc 0 s, .out 0 (-s), .out 1 (-s), .inc 1 s]

/-- The four modes of the opposite charge: on an even vertex the positive modes `l₋, r₊, u₊, d₋`,
on an odd one the negative modes `l₊, r₋, u₋, d₊`. Source: arXiv:1507.08837, lines 292–296. -/
def oppModes (s : ℤˣ) : Fin 4 → Mode (Fin 2) (Fin 2) :=
  ![.inc 0 (-s), .out 0 s, .out 1 s, .inc 1 (-s)]

theorem bijective_modes (s : ℤˣ) : Function.Bijective (Sum.elim (sameModes s) (oppModes s)) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- **The Gaussian fiducial states that satisfy the virtual Gauss law**: a state
`exp(Σ_{ij} T̂_{ij} α_i† α_j†) |Ω⟩` satisfies `G₀ F = q F` if and only if there is no static charge,
`q = 0`, and `F = exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩` on an even vertex or
`F = exp(Σ_{ij} T_{ij} b_i† a_j†) |Ω⟩` on an odd one, with `i = 0, …, 4` and `j = 1, …, 4`. The
matrix `T` is unique, so the state depends on exactly `20` complex parameters. Source:
arXiv:1507.08837, Statement `th:gauss` (lines 301–337). -/
theorem gauss_fiducial_iff (s : ℤˣ) (F : Fock (Mode (Fin 2) (Fin 2))) (q : ℂ) :
    ((∃ T, F = gaussianState T) ∧ gauss s F = q • F) ↔
      q = 0 ∧ ∃! T : Matrix (Fin 5) (Fin 4) ℂ,
        F = IsNilpotent.exp (pairingOf (sameModes s) (oppModes s) T) 1 := by
  rw [gauss_eq_chargeOp]
  refine gaussian_and_charge_iff (bijective_modes s) (e := ((s : ℤ) : ℂ)) (by simp) ?_ ?_ F q
  · intro p
    fin_cases p <;> simp [sameModes, weight]
  · intro p
    fin_cases p <;> simp [oppModes, weight]

/-- **The most general fiducial state of the virtual Gauss law**: `G₀ F = q F` if and only if `F`
is created from the vacuum by an operator `Σ_n α_n δ_{w(n), q} ∏ c†`, with one free coefficient for
every set of occupied modes of charge `q`; the products are taken in an arbitrary fixed order of
the modes. For `q = 0` the delta symbol is `δ_{Q_p + E_l + E_d, E_r + E_u}`. Source:
arXiv:1511.08426, `AFermU1` (lines 664–669). -/
theorem gauss_eq_smul_iff_exists [LinearOrder (Mode O I)] (s : ℤˣ) (q : ℤ)
    (F : Fock (Mode O I)) :
    gauss s F = (q : ℂ) • F ↔
      ∃ α, F = chargedOp (fun x ↦ ((weight s x : ℤˣ) : ℤ)) q α 1 := by
  rw [← chargeOp_eq_smul_iff_exists, gauss_eq_chargeOp]
  convert Iff.rfl

omit [DecidableEq O] [DecidableEq I] in
/-- **The even parity of the fiducial operators** of charge zero. Source: arXiv:1511.08426,
lines 681–682. -/
theorem commute_parity_fiducialOp [LinearOrder (Mode O I)] (s : ℤˣ)
    (α : Finset (Mode O I) → ℂ) :
    Commute parity (chargedOp (fun x ↦ ((weight s x : ℤˣ) : ℤ)) 0 α) :=
  commute_parity_chargedOp (fun x ↦ by
    rcases Int.units_eq_one_or (weight s x) with h | h <;> rw [h] <;> decide) Even.zero α

/-- **A pair created on the vacuum is not an exponential**: `c†_i c†_j |Ω⟩` is a Gaussian state
(for `i ≠ j`) without vacuum amplitude, so it is none of the states `exp(Σ T c† c†) |Ω⟩`, although
it satisfies the Gauss law of charge zero when `i` and `j` have opposite weights. -/
theorem cdag_cdag_ne_gaussianState (i j : Mode O I) (T : Matrix (Mode O I) (Mode O I) ℂ) :
    cdag i (cdag j 1) ≠ gaussianState T := fun h ↦ by
  have h1 := congrArg (ExteriorAlgebra.algebraMapInv (R := ℂ)) h
  rw [algebraMapInv_cdag, algebraMapInv_gaussianState] at h1
  exact zero_ne_one h1

/-- The pair `c†_i c†_j |Ω⟩` has charge `w_i + w_j`. -/
theorem gauss_cdag_cdag (s : ℤˣ) (i j : Mode O I) :
    gauss s (cdag i (cdag j (1 : Fock (Mode O I)))) =
      (((weight s i : ℤ) : ℂ) + ((weight s j : ℤ) : ℂ)) • cdag i (cdag j 1) := by
  have h : ∀ (w : Mode O I → ℂ) (i : Mode O I) (x : Fock (Mode O I)),
      oneBody (diagonal w) (cdag i x) = cdag i (oneBody (diagonal w) x) + w i • cdag i x :=
    fun w i x ↦ by
      have h1 := LinearMap.congr_fun (oneBody_mul_cdag (diagonal w) i) x
      rw [LinearMap.add_apply, LinearMap.sum_apply,
        Fintype.sum_eq_single i fun k hk ↦ by simp [hk]] at h1
      simpa using h1
  rw [gauss_eq_chargeOp, chargeOp_eq_oneBody, h, h, oneBody_apply_one, map_zero, zero_add,
    map_smul, ← add_smul, add_comm]

/-! ### Gauging: the electric fields on the links -/

/-- The pairing of the fluxes `l : O → ℤ` with the angles `f : O → ℂˣ` of independent
transformations of the links: `l ↦ (f ↦ ∏_o f_o^{l_o})`. -/
def fluxPairing : Multiplicative (O → ℤ) →* (O → ℂˣ) →* ℂˣ where
  toFun l :=
    { toFun := fun f ↦ ∏ o, f o ^ (Multiplicative.toAdd l) o
      map_one' := by simp
      map_mul' := fun f g ↦ by simp [mul_zpow, Finset.prod_mul_distrib] }
  map_one' := by ext; simp
  map_mul' l l' := by
    ext
    simp [_root_.zpow_add, Finset.prod_mul_distrib]

/-- The flux one on the link `o` pairs with the angles `f` to `f_o`. -/
theorem fluxPairing_single (f : O → ℂˣ) (o : O) :
    fluxPairing (Multiplicative.ofAdd (Pi.single o 1)) f = f o := by
  change ∏ o', f o' ^ (Pi.single o 1 : O → ℤ) o' = f o
  rw [Fintype.prod_eq_single o fun o' h ↦ by simp [h]]
  simp

/-- The operators on the links at a vertex: the outgoing links carry the fluxes `l : O → ℤ`. -/
abbrev LinkAlg (O : Type*) : Type _ := Module.End ℂ ((O → ℤ) →₀ ℂ)

/-- The operators at a vertex: those on the fermions tensored with those on the outgoing links. -/
abbrev VertexAlg (O I : Type*) [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] : Type _ :=
  Module.End ℂ (Fock (Mode O I)) ⊗[ℂ] LinkAlg O

/-- The transform `U X U⁻¹` of an operator at the vertex by an invertible one. -/
def transform (K : (VertexAlg O I)ˣ) (X : VertexAlg O I) : VertexAlg O I :=
  ↑K * X * ↑K⁻¹

/-- Transforming by a product is transforming twice. -/
theorem transform_mul (K L : (VertexAlg O I)ˣ) (X : VertexAlg O I) :
    transform (K * L) X = transform K (transform L X) := by
  simp only [transform, Units.val_mul, _root_.mul_inv_rev, mul_assoc]

variable (wp wm : O → (O → ℤ) → ℂ)

/-- **The replacement of the virtual creation operators**: the factor on the links that multiplies
the creation operator of a mode, `α_±† ↦ Σ_±^α α_±†` on an outgoing leg and one on the other modes.
The raising and lowering operators carry arbitrary weights `wp`, `wm`. Source: arXiv:1507.08837, `reps`
(lines 1445–1458). -/
def linkFactor : Mode O I → LinkAlg O
  | .psi => 1
  | .out o σ => if σ = 1 then AbelianFlux.raiseW (Pi.single o 1) (wp o)
      else AbelianFlux.lowerW (Pi.single o 1) (wm o)
  | .inc _ _ => 1

/-- A transformation of the modes by phases, `c†_x ↦ p_x c†_x`. -/
def modePhase : (Mode O I → ℂˣ) →* (VertexAlg O I)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun p ↦ secondQ (diagonal fun x ↦ (p x : ℂ)) ⊗ₜ[ℂ] 1
      map_one' := by
        simp only [Pi.one_apply, Units.val_one, Matrix.diagonal_one, secondQ_one]
        rfl
      map_mul' := fun p q ↦ by
        simp only [Pi.mul_apply, Units.val_mul, ← Matrix.diagonal_mul_diagonal, secondQ_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one] }

/-- The transformation of the links by the phases `f_o`, `|l⟩ ↦ ∏_o f_o^{l_o} |l⟩`. -/
def linkPhase : (O → ℂˣ) →* (VertexAlg O I)ˣ :=
  (Units.map (Algebra.TensorProduct.includeRight :
    LinkAlg O →ₐ[ℂ] Module.End ℂ (Fock (Mode O I)) ⊗[ℂ] LinkAlg O).toMonoidHom).comp
    (AbelianFlux.rightUnits fluxPairing)

/-- The phases by which a transformation of the links multiplies the link operators. -/
def outPhase (f : O → ℂˣ) : Mode O I → ℂˣ
  | .psi => 1
  | .out o σ => f o ^ (σ : ℤ)
  | .inc _ _ => 1

omit [DecidableEq I] [Fintype I] in
/-- `U Σ_± U† = f_o^{±1} Σ_±`. Source: arXiv:1507.08837, lines 1460–1462. -/
theorem linkPhase_mul_linkFactor (f : O → ℂˣ) (x : Mode O I) :
    diagEnd (AbelianFlux.fluxChar fluxPairing f) * linkFactor wp wm x =
      ((outPhase f x : ℂˣ) : ℂ) • (linkFactor wp wm x *
        diagEnd (AbelianFlux.fluxChar fluxPairing f)) := by
  have hs : ∀ (g : O → ℂˣ) (o : O), AbelianFlux.fluxChar fluxPairing g (Pi.single o 1) = g o :=
    fun g o ↦ congrArg Units.val (fluxPairing_single g o)
  rcases x with _ | ⟨o, σ⟩ | ⟨i, σ⟩
  · simp [linkFactor, outPhase]
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [linkFactor, ite_true, outPhase, Units.val_one, zpow_one]
      rw [AbelianFlux.diagEnd_fluxChar_mul_raiseW, hs, mul_assoc, ← Algebra.smul_def]
    · simp only [linkFactor, show (-1 : ℤˣ) ≠ 1 by decide, ite_false, outPhase, Units.val_neg,
        Units.val_one, _root_.zpow_neg, zpow_one]
      rw [AbelianFlux.diagEnd_fluxChar_mul_lowerW, hs, mul_assoc, ← Algebra.smul_def, Pi.inv_apply]
  · simp [linkFactor, outPhase]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → Mode O I) (b : κ → Mode O I)

/-- **The gauged fiducial operator** `A_b`: the exponential `exp(Σ_{ij} T_{ij} a_i† b_j†)` with the
creation operators of the outgoing legs multiplied by the raising and lowering operators of the
links. Source: arXiv:1507.08837, lines 1396–1402 and `reps` (lines 1445–1458). -/
def gaugedOp (T : Matrix ι κ ℂ) : VertexAlg O I :=
  IsNilpotent.exp (dressedPairingOf a b (diagonal (linkFactor wp wm)) T)

variable {a b}

omit [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
/-- Phases `r` of the modes with `r_{a_i} r_{b_j} = 1` wherever `T_{ij} ≠ 0` fix the matrix `T`
extended by zero to all modes. -/
theorem phase_mul_extend_mul_phase {n : Type*} [Fintype n] [DecidableEq n] {a : ι → n} {b : κ → n}
    {T : Matrix ι κ ℂ} {r : n → ℂˣ} (hr : ∀ i j, T i j ≠ 0 → r (a i) * r (b j) = 1) :
    (diagonal fun x ↦ (r x : ℂ)) *
        ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) *
          (diagonal fun x ↦ (r x : ℂ))ᵀ =
      (1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ := by
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, extend_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  split_ifs with hij
  · by_cases hT : T p' q = 0
    · simp [hT]
    · rw [hij.1, hij.2, mul_right_comm, ← Units.val_mul, hr p' q hT, Units.val_one, one_mul]
  · simp

/-- **The transform of the gauged fiducial operator** by phases `p` of the modes and `f` of the
links: if `p · f^± = r t` on the dressed modes and `r_{a_i} r_{b_j} = 1` wherever `T_{ij} ≠ 0`, it
multiplies the dressed creation operators by `t`. -/
theorem transform_gaugedOp {T : Matrix ι κ ℂ} {p t r : Mode O I → ℂˣ} {f : O → ℂˣ}
    (h : p * outPhase f = r * t) (hr : ∀ i j, T i j ≠ 0 → r (a i) * r (b j) = 1) :
    transform (modePhase p * linkPhase f) (gaugedOp wp wm a b T) =
      IsNilpotent.exp (dressedPairingOf a b
        (diagonal fun x ↦ (t x : ℂ) • linkFactor wp wm x) T) := by
  refine (Units.mul_inv_eq_iff_eq_mul (modePhase p * linkPhase f)).mpr ?_
  have hK : (modePhase p * linkPhase f : (VertexAlg O I)ˣ).val =
      secondQ (diagonal fun x ↦ (p x : ℂ)) ⊗ₜ[ℂ]
        diagEnd (AbelianFlux.fluxChar fluxPairing f) := by
    rw [Units.val_mul]
    change (secondQ (diagonal fun x ↦ (p x : ℂ)) ⊗ₜ[ℂ] 1) *
      (1 ⊗ₜ[ℂ] diagEnd (AbelianFlux.fluxChar fluxPairing f)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hK, gaugedOp, dressedPairingOf_eq a b, dressedPairingOf_eq a b,
    tmul_mul_exp_dressedPairingOf (N := diagonal fun x ↦ (r x : ℂ))
      (W' := diagonal fun x ↦ (t x : ℂ) • linkFactor wp wm x) ?_, phase_mul_extend_mul_phase hr]
  · intro k i
    have hx := congrArg Units.val (congrFun h i)
    simp only [Pi.mul_apply, Units.val_mul] at hx
    by_cases hki : k = i
    · subst hki
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm]) (by simp),
        Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl]) (by simp)]
      simp only [Matrix.diagonal_apply_eq, linkPhase_mul_linkFactor, smul_smul, hx, smul_mul_assoc]
    · rw [Finset.sum_eq_zero fun l _ ↦ ?_, Finset.sum_eq_zero fun l _ ↦ ?_, zero_mul]
      · by_cases hl : l = i
        · subst hl
          simp [hki]
        · simp [hl]
      · by_cases hl : k = l
        · subst hl
          simp [hki]
        · simp [hl]

/-- Two transformations of the modes and the links agree on the gauged operator when their phases
on the dressed modes differ by phases `r_x` with `r_{a_i} r_{b_j} = 1` wherever `T_{ij} ≠ 0`. -/
theorem transform_eq_transform {T : Matrix ι κ ℂ} {p p' r : Mode O I → ℂˣ} {f f' : O → ℂˣ}
    (h : p * outPhase f = r * (p' * outPhase f'))
    (hr : ∀ i j, T i j ≠ 0 → r (a i) * r (b j) = 1) :
    transform (modePhase p * linkPhase f) (gaugedOp wp wm a b T) =
      transform (modePhase p' * linkPhase f') (gaugedOp wp wm a b T) := by
  rw [transform_gaugedOp wp wm h hr,
    transform_gaugedOp wp wm (r := 1) (one_mul _).symm (by simp)]

/-- The phases of `U_ψ = e^{iφ s ψ†ψ}`, with `z = e^{iφ}`. -/
def psiPhase (s : ℤˣ) (z : ℂˣ) : Mode O I → ℂˣ
  | .psi => z ^ (s : ℤ)
  | _ => 1

/-- The phases of `∏_i U_V^i = e^{iφ Σ_i E_i}`, the product over the incoming legs, with
`z = e^{iφ}`. -/
def inPhase (z : ℂˣ) : Mode O I → ℂˣ
  | .inc _ σ => z ^ (σ : ℤ)
  | _ => 1

omit [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
theorem outPhase_one : outPhase (1 : O → ℂˣ) = (1 : Mode O I → ℂˣ) := by
  funext x
  rcases x with _ | _ | _ <;> simp [outPhase]

/-- **Properties ii and iii of the gauged fiducial operator**: on an outgoing leg the virtual
transformation `U_V^o = e^{iφ E_o}` acts as the physical one `U_o = e^{iφ Σ^o}` on the link,
`U_V^o A_b U_V^o† = U_o A_b U_o†`. No condition on `T` is needed. Source: arXiv:1507.08837,
Statement `lemma:local`, ii and iii (lines 1411–1423), proved in lines 1460–1463. -/
theorem transform_outgoing (T : Matrix ι κ ℂ) (o : O) (z : ℂˣ) :
    transform (modePhase (outPhase (Pi.mulSingle o z))) (gaugedOp wp wm a b T) =
      transform (linkPhase (Pi.mulSingle o z)) (gaugedOp wp wm a b T) := by
  have h := transform_eq_transform wp wm (T := T) (a := a) (b := b)
    (p := outPhase (Pi.mulSingle o z)) (p' := 1) (r := 1) (f := 1) (f' := Pi.mulSingle o z)
    (by simp [outPhase_one]) (by simp)
  simpa only [map_one, mul_one, one_mul] using h

/-- **Property i of the gauged fiducial operator**: when `T` couples modes of opposite charge only,
`U_V^l U_V^d A_b (U_V^l U_V^d)† = U_s U_t U_ψ† A_b (U_s U_t U_ψ†)†`. Source: arXiv:1507.08837,
Statement `lemma:local`, i (lines 1411–1423), proved in lines 1465–1467. -/
theorem transform_incoming {s : ℤˣ} {T : Matrix ι κ ℂ}
    (hT : ∀ i j, T i j ≠ 0 → weight s (a i) = -weight s (b j)) (z : ℂˣ) :
    transform (modePhase (inPhase z)) (gaugedOp wp wm a b T) =
      transform ((modePhase (psiPhase s z))⁻¹ * linkPhase fun _ ↦ z) (gaugedOp wp wm a b T) := by
  have h := transform_eq_transform wp wm (T := T) (a := a) (b := b) (p := inPhase z)
    (p' := (psiPhase s z)⁻¹) (r := fun x ↦ (z ^ ((weight s x : ℤˣ) : ℤ))⁻¹) (f := 1)
    (f' := fun _ ↦ z) ?_ ?_
  · simpa only [map_one, mul_one, map_inv] using h
  · funext x
    rcases x with _ | _ | _ <;>
      simp [outPhase, inPhase, psiPhase, weight]
  · intro i j hij
    simp [hT i j hij]

/-- The physical Gauss transformation `e^{iφ G}` restricted to the vertex, with the transformation
of the incoming links replaced by that of the virtual modes of the incoming legs:
`U_s U_t U_V^l† U_V^d† U_ψ†`. -/
def gaussUnit (s : ℤˣ) (z : ℂˣ) : (VertexAlg O I)ˣ :=
  (modePhase (inPhase z))⁻¹ * ((modePhase (psiPhase s z))⁻¹ * linkPhase fun _ ↦ z)

/-- **The Gauss law of the gauged fiducial operator**:
`U_s U_t U_V^l† U_V^d† U_ψ†` commutes with `A_b`. -/
theorem transform_gaussUnit {s : ℤˣ} {T : Matrix ι κ ℂ}
    (hT : ∀ i j, T i j ≠ 0 → weight s (a i) = -weight s (b j)) (z : ℂˣ) :
    transform (gaussUnit s z) (gaugedOp wp wm a b T) = gaugedOp wp wm a b T := by
  rw [gaussUnit, transform_mul, ← transform_incoming wp wm hT, ← transform_mul, inv_mul_cancel]
  simp [transform]

/-! ### The gauged fiducial state -/

/-- The action of the operators at a vertex on the states of the fermions and the links. -/
def act : VertexAlg O I →ₐ[ℂ] Module.End ℂ (Fock (Mode O I) ⊗[ℂ] ((O → ℤ) →₀ ℂ)) :=
  Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)

variable (O I) in
/-- The vacuum `|Ω⟩` of the vertex: no fermions, and flux zero on the outgoing links. -/
def vacuum : Fock (Mode O I) ⊗[ℂ] ((O → ℤ) →₀ ℂ) :=
  1 ⊗ₜ[ℂ] Finsupp.single 0 1

variable (a b) in
/-- **The gauged fiducial state** `|F_b⟩ = A_b |Ω_p⟩ |0_s⟩ |0_t⟩ |Ω_v⟩`. Source: arXiv:1507.08837,
lines 1396–1401. -/
def gaugedState (T : Matrix ι κ ℂ) : Fock (Mode O I) ⊗[ℂ] ((O → ℤ) →₀ ℂ) :=
  act (gaugedOp wp wm a b T) (vacuum O I)

/-- Phases of the modes fix the vacuum. -/
theorem act_modePhase_vacuum (p : Mode O I → ℂˣ) :
    act (modePhase p : (VertexAlg O I)ˣ).val (vacuum O I) = vacuum O I := by
  change TensorProduct.map (secondQ _) (1 : LinkAlg O) (1 ⊗ₜ[ℂ] _) = _
  rw [TensorProduct.map_tmul, secondQ_apply_one]
  rfl

/-- Phases of the links fix the vacuum. -/
theorem act_linkPhase_vacuum (f : O → ℂˣ) :
    act (linkPhase f : (VertexAlg O I)ˣ).val (vacuum O I) = vacuum O I := by
  change TensorProduct.map (1 : Module.End ℂ (Fock (Mode O I)))
    (diagEnd (AbelianFlux.fluxChar fluxPairing f)) (1 ⊗ₜ[ℂ] _) = _
  rw [TensorProduct.map_tmul, diagEnd_single]
  simp [AbelianFlux.fluxChar, vacuum]

/-- An operator that fixes the vacuum acts on a state `X |Ω⟩` by transforming `X`. -/
theorem act_apply_vacuum {K : (VertexAlg O I)ˣ}
    (hK : act K.val (vacuum O I) = vacuum O I) (X : VertexAlg O I) :
    act K.val (act X (vacuum O I)) = act (transform K X) (vacuum O I) := by
  have h : act (K⁻¹ : (VertexAlg O I)ˣ).val (vacuum O I) = vacuum O I := by
    conv_lhs => rw [← hK]
    rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
  rw [transform, map_mul, Module.End.mul_apply, h, map_mul, Module.End.mul_apply]

/-- **Conditions II and III of Statement `lemma:local`**: `U_V^r |F_b⟩ = U_s |F_b⟩` and
`U_V^u |F_b⟩ = U_t |F_b⟩`. Source: arXiv:1507.08837, lines 1411–1417. -/
theorem outgoing_gaugedState (T : Matrix ι κ ℂ) (o : O) (z : ℂˣ) :
    act (modePhase (outPhase (Pi.mulSingle o z)) : (VertexAlg O I)ˣ).val
        (gaugedState wp wm a b T) =
      act (linkPhase (Pi.mulSingle o z) : (VertexAlg O I)ˣ).val (gaugedState wp wm a b T) := by
  rw [gaugedState, act_apply_vacuum (act_modePhase_vacuum _),
    act_apply_vacuum (act_linkPhase_vacuum _), transform_outgoing]

/-- A product of operators that fix the vacuum fixes it. -/
theorem act_unit_mul_vacuum {K L : (VertexAlg O I)ˣ}
    (hK : act K.val (vacuum O I) = vacuum O I)
    (hL : act L.val (vacuum O I) = vacuum O I) :
    act (K * L : (VertexAlg O I)ˣ).val (vacuum O I) = vacuum O I := by
  rw [Units.val_mul, map_mul, Module.End.mul_apply, hL, hK]

/-- **Condition I of Statement `lemma:local`**:
`U_V^l U_V^d |F_b⟩ = U_s U_t U_ψ† |F_b⟩`. Source: arXiv:1507.08837, lines 1411–1417. -/
theorem incoming_gaugedState {s : ℤˣ} {T : Matrix ι κ ℂ}
    (hT : ∀ i j, T i j ≠ 0 → weight s (a i) = -weight s (b j)) (z : ℂˣ) :
    act (modePhase (inPhase z) : (VertexAlg O I)ˣ).val (gaugedState wp wm a b T) =
      act ((modePhase (psiPhase s z))⁻¹ * linkPhase fun _ ↦ z : (VertexAlg O I)ˣ).val
        (gaugedState wp wm a b T) := by
  rw [gaugedState, act_apply_vacuum (act_modePhase_vacuum _), act_apply_vacuum,
    transform_incoming wp wm hT]
  rw [← map_inv]
  exact act_unit_mul_vacuum (act_modePhase_vacuum _) (act_linkPhase_vacuum _)

/-- **The physical Gauss law of the gauged fiducial state**: the Gauss transformation at the
vertex fixes `|F_b⟩`. Source: arXiv:1507.08837, `loclaw` (lines 1343–1360) and Statement
`lemma:local`. -/
theorem gaussUnit_gaugedState {s : ℤˣ} {T : Matrix ι κ ℂ}
    (hT : ∀ i j, T i j ≠ 0 → weight s (a i) = -weight s (b j)) (z : ℂˣ) :
    act (gaussUnit s z : (VertexAlg O I)ˣ).val (gaugedState wp wm a b T) =
      gaugedState wp wm a b T := by
  rw [gaugedState, act_apply_vacuum, transform_gaussUnit wp wm hT]
  rw [gaussUnit, ← map_inv, ← map_inv]
  exact act_unit_mul_vacuum (act_modePhase_vacuum _)
    (act_unit_mul_vacuum (act_modePhase_vacuum _) (act_linkPhase_vacuum _))

end U1

end FermionicPEPS

end LGT
