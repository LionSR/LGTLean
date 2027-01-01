/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.States.PEPS.Fermionic.GaussianAbelian
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The Gaussian state of the `ℤ₃` pure gauge theory

On the square torus there is no physical fermion, and each of the four legs `l`, `r`, `u`, `d` of a
vertex carries two virtual fermions `α_±`. With the virtual Gauss operator
`E_r + E_u - E_l - E_d`, `E_α = α₊†α₊ - α₋†α₋`, the modes `l_+, r_-, u_-, d_+` are negative and
`l_-, r_+, u_+, d_-` positive. The state is that of the vertex operators
`exp(Σ_{ij} M_{ij} a_i† b_j†)`, with `a` the negative and `b` the positive modes, and of the bond
operators `exp(Σ_σ α_σ† β_σ†)`, with `α` the outgoing and `β` the incoming leg of the link.

It is gauge invariant for the phases `χ(g)^{±1}` of any character `χ` of any group and any `4 × 4`
matrices `M x` (`LGT.FermionicPEPS.PureGauge.gaussian`), and for a finite group its background
fields have the probability `√det((1 - Γ_in(𝒢) M_D)/2)`, normalized
(`LGT.FermionicPEPS.PureGauge.configProb_eq`). The illustration of the source is `G = ℤ₃`,
`χ(q) = e^{2πiq/3}` and the two-parameter matrix `LGT.FermionicPEPS.PureGauge.sourceMatrix`
(`LGT.FermionicPEPS.PureGauge.configProb_zmod`).

The modes are labelled as in arXiv:1507.08837, without the exchange of the signs on the odd sites
made in arXiv:1710.11013, which "does not change the operator `A`" (line 662): the bond
operator then pairs equal signs, the background field is not staggered, and the torus may have odd
length.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appf`, lines 612–701; Zohar,
Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 268–300.

## Main definitions

* `LGT.FermionicPEPS.PureGauge.vertexMatrix`, `LGT.FermionicPEPS.PureGauge.bondMatrix` — the
  matrices of the vertices and of the bonds.
* `LGT.FermionicPEPS.PureGauge.gaussian` — the fermionic projected entangled pair state.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace PureGauge

variable {L : ℕ}

/-- The modes: none at the vertices, and two of signs `±1` at each end of a link. -/
abbrev TorusMode (L : ℕ) : Type _ :=
  Mode (fun _ : ZMod L × ZMod L ↦ Empty) (fun _ : (ZMod L × ZMod L) × Bool ↦ ℤˣ) fun _ ↦ ℤˣ

/-- The sign with which the number of a mode enters the virtual Gauss operator. Source:
arXiv:1507.08837, `fiducialG`. -/
def charge : TorusMode L → ℤˣ
  | .inl i => i.2.elim
  | .inr (.inl i) => i.2
  | .inr (.inr i) => -i.2

/-- The leg of a mode, in the order `l, r, u, d`. -/
def leg : TorusMode L → Fin 4
  | .inl i => i.2.elim
  | .inr (.inl i) => if i.1.2 then 2 else 1
  | .inr (.inr i) => if i.1.2 then 3 else 0

/-- **The matrix of a vertex**: `Σ_{ij} M_{ij} a_i† b_j†`, with `a = (l_+, r_-, u_-, d_+)` the
negative and `b = (l_-, r_+, u_+, d_-)` the positive modes. Source: arXiv:1710.11013,
lines 624–648; arXiv:1507.08837, `eqA`. -/
def vertexMatrix (M : Matrix (Fin 4) (Fin 4) ℂ) (x : ZMod L × ZMod L) :
    Matrix (VertexMode (fun _ ↦ Empty) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L) x)
      (VertexMode (fun _ ↦ Empty) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L) x) ℂ :=
  of fun i j ↦ if charge i.val = -1 ∧ charge j.val = 1 then M (leg i.val) (leg j.val) else 0

/-- **The matrix of a bond**: `Σ_σ α_σ† β_σ†`, with `α` the outgoing and `β` the incoming leg.
Source: arXiv:1710.11013, lines 650–653, in the labelling of arXiv:1507.08837. -/
def bondMatrix : Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ :=
  fromBlocks 0 1 0 0

/-- **The matrix of the source**, with the amplitude `y` of straight flux lines and the amplitude
`z` of corners. Source: arXiv:1710.11013, lines 632–640. -/
def sourceMatrix (y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, y, z / √2, z / √2;
    -y, 0, -(z / √2), z / √2;
    -(z / √2), z / √2, 0, y;
    -(z / √2), -(z / √2), -y, 0]

variable {G : Type*} [Group G] (χ : G →* Circle)

/-- The phases of the two modes of a leg: `χ` and its inverse. -/
def signChar (σ : ℤˣ) : G →* Circle :=
  if σ = 1 then χ else χ⁻¹

theorem signChar_mul_neg (σ : ℤˣ) (g : G) : signChar χ σ g * signChar χ (-σ) g = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signChar]

variable (G) in
/-- The representation on the physical modes, of which there are none. -/
abbrev physicalRep : ZMod L × ZMod L → G →* Matrix Empty Empty ℂ :=
  fun _ ↦ diagonalRep fun _ ↦ 1

variable (L) in
/-- The representation on the outgoing legs: the mode `α_σ` has the phase `χ(g)^σ`. -/
abbrev outRep : (ZMod L × ZMod L) × Bool → G →* Matrix ℤˣ ℤˣ ℂ :=
  fun _ ↦ diagonalRep (signChar χ)

variable (L) in
/-- The representation on the incoming legs: the mode `α_σ` has the phase `χ(g)^{-σ}`. -/
abbrev inRep : (ZMod L × ZMod L) × Bool → G →* Matrix ℤˣ ℤˣ ℂ :=
  fun _ ↦ diagonalRep fun σ ↦ signChar χ (-σ)

private theorem modeChar_eq (i : TorusMode L) :
    modeChar (fun _ _ ↦ 1) (fun _ ↦ signChar χ) (fun _ σ ↦ signChar χ (-σ)) i =
      signChar χ (charge i) := by
  rcases i with i | i | i
  · exact i.2.elim
  · rfl
  · rfl

variable [NeZero L]

/-- **The Gaussian state of the pure gauge theory on the square torus**, for a character of an
arbitrary group and arbitrary matrices at the vertices. Source: arXiv:1710.11013, appendix `appf`,
lines 612–660. -/
def gaussian (M : ZMod L × ZMod L → Matrix (Fin 4) (Fin 4) ℂ) :
    FermionicPEPS (squareTorus L) (physicalRep G) (outRep L χ) (inRep L χ) :=
  FermionicPEPS.gaussian (fun x ↦ vertexMatrix (M x) x) (fun _ ↦ bondMatrix)
    (fun x g ↦ (vertexRep_diagonalRep_iff x g _).mpr fun i j h ↦ by
      rw [modeChar_eq, modeChar_eq]
      have h' : charge j.val = -charge i.val := by
        by_contra hne
        refine h ?_
        rw [Matrix.sub_apply, transpose_apply, vertexMatrix, of_apply, of_apply,
          ite_eq_right fun hc ↦ hne (by rw [hc.1, hc.2, neg_neg]),
          ite_eq_right fun hc ↦ hne (by rw [hc.1, hc.2]), sub_zero]
      rw [h', signChar_mul_neg])
    (fun e g ↦ (linkRep_diagonalRep_iff e g _).mpr fun i j h ↦ by
      rcases i with σ | σ <;> rcases j with τ | τ
      · simp [bondMatrix] at h
      · have : σ = τ := by
          by_contra hne
          simp [bondMatrix, hne] at h
        subst this
        exact signChar_mul_neg χ σ g
      · have : τ = σ := by
          by_contra hne
          simp [bondMatrix, hne] at h
        subst this
        rw [mul_comm]
        exact signChar_mul_neg χ τ g
      · simp [bondMatrix] at h)

/-- **The probability of a background field of the pure gauge theory** for a finite group:
`p(𝒢) = √det((1 - Γ_in(𝒢) M)/2) / Σ_𝒢' √det((1 - Γ_in(𝒢') M)/2)`. Source: arXiv:1710.11013,
`overlap`, lines 517–522, and appendix `appf`, line 701. -/
theorem configProb_eq [Fintype G] [LinearOrder (TorusMode L)]
    (M : ZMod L × ZMod L → Matrix (Fin 4) (Fin 4) ℂ) (g : (ZMod L × ZMod L) × Bool → G) :
    GroupElement.configProb (FermionFock.basis (TorusMode L)) (gaussian χ M).backgroundState g =
      overlapWeight (squareTorus L) (fun x ↦ vertexMatrix (M x) x) (fun _ ↦ bondMatrix)
          (outRep L χ) g /
        ∑ g', overlapWeight (squareTorus L) (fun x ↦ vertexMatrix (M x) x) (fun _ ↦ bondMatrix)
          (outRep L χ) g' :=
  configProb_gaussian (fun _ g ↦ diagonalRep_mem_unitaryGroup _ g) g

/-- The character `q ↦ e^{2πiq/N}` of `ℤ_N`. Source: arXiv:1710.11013, lines 695–699. -/
def zmodChar (N : ℕ) [NeZero N] : Multiplicative (ZMod N) →* Circle :=
  ZMod.toCircle.toMonoidHom

/-- **The `ℤ₃` illustration of the source**: the probability of a background field for the
parameters `y` and `z`. Source: arXiv:1710.11013, appendix `appf`, lines 612–701. -/
theorem configProb_zmod [LinearOrder (TorusMode L)] (y z : ℂ)
    (g : (ZMod L × ZMod L) × Bool → Multiplicative (ZMod 3)) :
    GroupElement.configProb (FermionFock.basis (TorusMode L))
        (gaussian (zmodChar 3) fun _ ↦ sourceMatrix y z).backgroundState g =
      overlapWeight (squareTorus L) (fun x ↦ vertexMatrix (sourceMatrix y z) x)
          (fun _ ↦ bondMatrix) (outRep L (zmodChar 3)) g /
        ∑ g', overlapWeight (squareTorus L) (fun x ↦ vertexMatrix (sourceMatrix y z) x)
          (fun _ ↦ bondMatrix) (outRep L (zmodChar 3)) g' :=
  configProb_eq _ _ g

end PureGauge

end FermionicPEPS

end LGT

end
