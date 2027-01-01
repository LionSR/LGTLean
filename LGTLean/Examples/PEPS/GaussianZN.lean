/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianZ3
import LGTLean.Examples.PEPS.VirtualGaussLaw
import LGTLean.States.PEPS.Fermionic.GaugedCompact
import LGTLean.States.PEPS.Fermionic.GaussianAbelian
import LGTLean.States.PEPS.Fermionic.GaussianProbability

/-!
# The wave function of the `ℤ_N` gauge theory and its gauge invariance

Emonts, Bañuls, Cirac and Zohar take as wave function of a configuration `𝒢` of the gauge field

`Ψ(𝒢) = ⟨Ω| ∏_ℓ ω_ℓ ∏_ℓ 𝒰_𝒢(ℓ) ∏_x A(x) |Ω⟩`

with two virtual fermions `k_±` at every end of a link, `A = exp(Σ T_{ij} a†_i b†_j)` with
`a = (l_+, r_-, u_-, d_+)`, `b = (l_-, r_+, u_+, d_-)`, bonds that pair `r_±` with `l_∓` and `u_±`
with `d_∓`, and `𝒰_𝒢(ℓ)` a phase of the modes at the beginning of the link, and claim that
`Ψ` is gauge invariant. There is no matter; the staggering enters only the signs of the phases.

This file defines `Ψ` for an arbitrary rule `w` of the signs, `𝒰_𝒢(ℓ) k†_σ 𝒰_𝒢(ℓ)† =
χ(𝒢(ℓ))^{w(x, σ)} k†_σ` for the mode `k_σ` at the source `x` of `ℓ`
(`LGT.GaussianZN.waveFunction`), and proves the gauge invariance for the corrected rule
`w(x, σ) = (-1)^x σ` (`LGT.GaussianZN.waveFunction_gaugeAct`). The proof is that `Ψ` is then the
vacuum amplitude of an instance of `LGT.FermionicPEPS`, on any finite graph with alternating signs,
for any group `G` with a unitary character `χ` (`U(1)`, `ℤ_N`), and for arbitrary matrices of the
vertices that couple the modes `a` to the modes `b`. The square torus with the matrix `T(y, z)` of
the source is `LGT.GaussianZN.torusWaveFunction`.

The state of `LGT.FermionicPEPS.PureGauge.gaussian` has the same vertices with the mode labels of
arXiv:1710.11013: its bonds pair equal signs, and its phases are not staggered.

**Local fix (sign in the virtual electric field):** the rules that the printed formulas give are
different ones, and the wave function is then not gauge invariant; see
`LGTLean/Examples/PEPS/GaussianZNSigns.lean` and
`docs/paper-gaps/ebcz20_virtual_gauss_signs.tex`.

Source: arXiv:2008.00882, `main.tex`, lines 285–432 and 711–715.

## Main definitions

* `LGT.GaussianZN.waveFunction` — `Ψ(𝒢)` for a rule of the signs.
* `LGT.GaussianZN.state` — the instance of `LGT.FermionicPEPS`.
* `LGT.GaussianZN.torusWaveFunction` — `Ψ(𝒢)` on the torus.

## Main results

* `LGT.GaussianZN.waveFunction_eq` — `Ψ(𝒢)` as a contraction of two pairing states.
* `LGT.GaussianZN.waveFunction_gaugeAct`, `LGT.GaussianZN.torusWaveFunction_gaugeAct` — gauge
  invariance.
* `LGT.GaussianZN.state_gaugedState_mem_physical`,
  `LGT.GaussianZN.state_gaugedStateL2_mem_physical` — the Gauss laws of the state.
-/

open Matrix

noncomputable section

namespace LGT

namespace GaussianZN

open FermionFock FermionicPEPS

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### The wave function -/

/-- The modes: two virtual modes, of signs `±1`, at each end of every link, and no matter. Source:
arXiv:2008.00882, lines 309–312. -/
abbrev SignMode (V E : Type*) : Type _ :=
  Mode (fun _ : V ↦ Empty) (fun _ : E ↦ ℤˣ) fun _ : E ↦ ℤˣ

/-- The modes at a vertex. -/
abbrev VertexSignMode (Λ : Lattice V E) (x : V) : Type _ :=
  VertexMode (fun _ : V ↦ Empty) (fun _ : E ↦ ℤˣ) (fun _ : E ↦ ℤˣ) Λ x

/-- **The bond** pairs the mode `σ` at the source of a link with the mode `-σ` at its target.
Source: arXiv:2008.00882, lines 382–398, where the factor is `-1` for horizontal links, written as
`l†_± r†_∓`, and `1` for vertical ones. -/
def bond (β : ℂ) : Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ :=
  fromBlocks 0 (of fun σ τ ↦ if τ = -σ then β else 0) 0 0

/-- The operators `ω_ℓ` and `A(x)`, without a condition on the matrices, as a state whose symmetry
group is trivial. -/
def ungauged (Λ : Lattice V E) (T : ∀ x, Matrix (VertexSignMode Λ x) (VertexSignMode Λ x) ℂ)
    (B : E → Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ) :
    FermionicPEPS Λ (fun _ : V ↦ diagonalRep fun _ : Empty ↦ (1 : Unit →* Circle))
      (fun _ : E ↦ diagonalRep fun _ : ℤˣ ↦ (1 : Unit →* Circle))
      fun _ : E ↦ diagonalRep fun _ : ℤˣ ↦ (1 : Unit →* Circle) :=
  gaussian T B
    (fun x g ↦ (vertexRep_diagonalRep_iff x g _).mpr fun i j _ ↦ by
      have h : ∀ i : SignMode V E, modeChar (fun _ _ ↦ (1 : Unit →* Circle)) (fun _ _ ↦ 1)
          (fun _ _ ↦ 1) i g = 1 := by rintro (i | i | i) <;> rfl
      rw [h, h, one_mul])
    fun e g ↦ (linkRep_diagonalRep_iff e g _).mpr fun i j _ ↦ by
      have h : ∀ i : ℤˣ ⊕ ℤˣ, Sum.elim (fun _ ↦ (1 : Unit →* Circle)) (fun _ ↦ 1) i g = 1 := by
        rintro (i | i) <;> rfl
      rw [h, h, one_mul]

variable {G : Type*} [Group G]

/-- **The phases of the gauging operators** for a rule `w` of the signs: `k†_σ` at the source `x` of
a link is multiplied by `χ(g)^{w(x, σ)}`. The inverse in the definition is that of
`LGT.FermionicPEPS.gaugingOps`. -/
def gaugingRep (Λ : Lattice V E) (χ : G →* Circle) (w : V → ℤˣ → ℤˣ) (e : E) :
    G →* Matrix ℤˣ ℤˣ ℂ :=
  diagonalRep fun σ ↦ χ ^ (-((w (Λ.src e) σ : ℤˣ) : ℤ))

/-- **The wave function** `Ψ(𝒢) = ⟨Ω| ∏_ℓ ω_ℓ ∏_ℓ 𝒰_𝒢(ℓ) ∏_x A(x) |Ω⟩` for a rule `w` of the signs
of the gauging operators. Source: arXiv:2008.00882, `eq:fermionic_state_gauged`, lines 302–306. -/
def waveFunction (Λ : Lattice V E) (χ : G →* Circle) (w : V → ℤˣ → ℤˣ)
    (T : ∀ x, Matrix (VertexSignMode Λ x) (VertexSignMode Λ x) ℂ)
    (B : E → Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ) (g : E → G) : ℂ :=
  fockInner (SignMode V E) 1 ((ungauged Λ T B).linkProduct
    (gaugingOps (gaugingRep Λ χ w) g ((ungauged Λ T B).vertexProduct 1)))

/-- The gauging operators multiply the creation operators by phases: `𝒰_𝒢 k†_σ(ℓ) =
χ(𝒢(ℓ))^{w(x, σ)} k†_σ(ℓ) 𝒰_𝒢` for the mode `k_σ` at the source `x` of `ℓ`. Source:
arXiv:2008.00882, lines 367–376. -/
theorem gaugingOps_mul_cdag (Λ : Lattice V E) (χ : G →* Circle) (w : V → ℤˣ → ℤˣ) (g : E → G)
    (e : E) (σ : ℤˣ) :
    gaugingOps (n := fun _ : V ↦ Empty) (s := fun _ : E ↦ ℤˣ) (gaugingRep Λ χ w) g *
        cdag (.inr (.inl ⟨e, σ⟩)) =
      ((χ (g e) ^ ((w (Λ.src e) σ : ℤˣ) : ℤ) : Circle) : ℂ) •
        (cdag (.inr (.inl ⟨e, σ⟩)) * gaugingOps (gaugingRep Λ χ w) g) := by
  rw [gaugingOps, modeAct_apply, secondQ_mul_cdag, Finset.sum_eq_single (.inr (.inl ⟨e, σ⟩))]
  · rw [smul_mul_assoc]
    congr 1
    simp [localMatrix, gaugingRep, diagonalRep_apply]
  · intro i _ hi
    have h : localMatrix (n := fun _ : V ↦ Empty) (r := fun _ : E ↦ ℤˣ) (s := fun _ : E ↦ ℤˣ)
        (1, fun e ↦ gaugingRep Λ χ w e (g e)⁻¹, 1) i (.inr (.inl ⟨e, σ⟩)) = 0 := by
      rcases i with i | ⟨e', τ⟩ | i
      · rfl
      · simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_apply₂₂,
          fromBlocks_apply₁₁]
        by_cases he : e' = e
        · subst he
          rw [blockDiagonal'_apply_eq, gaugingRep, diagonalRep_apply, diagonal_apply_ne]
          rintro rfl
          exact hi rfl
        · rw [blockDiagonal'_apply_ne _ _ _ he]
      · rfl
    rw [h, zero_smul]
  · simp

variable {Λ : Lattice V E}

/-- **The wave function is the vacuum amplitude of the contraction** of the state of the vertices
with the state of the bonds in the background field. Source: arXiv:2008.00882, lines 434–436. -/
theorem waveFunction_eq (χ : G →* Circle) (w : V → ℤˣ → ℤˣ)
    (T : ∀ x, Matrix (VertexSignMode Λ x) (VertexSignMode Λ x) ℂ)
    (B : E → Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ) (g : E → G) :
    waveFunction Λ χ w T B g = fockInner _ 1
      (contract (bondState (gaugedBond (gaugingRep Λ χ w) B g)) (vertexState Λ T)) := by
  rw [waveFunction, ungauged, gaussian_vertexProduct_one, gaussian_linkProduct_apply,
    gaugingOps_eq, contract_secondQ, secondQ_one, one_apply_eq_self,
    secondQ_conjTranspose_gaugingMatrix_bondState, ← prodVec_one_one, fockInner_prodVec,
    show fockInner _ 1 (bondState B) = 1 from fockInner_one_gaussianState _, mul_one]

/-! ### The corrected signs -/

/-- The charge of a mode in `(-1)^x G_0(x)`, for the electric field `k_+† k_+ - k_-† k_-` of the
legs: `σ` for the mode `σ` of an outgoing link and `-σ` for that of an incoming one. The modes `a`
of the source are those of charge `-1`, the modes `b` those of charge `1`. Source: arXiv:2008.00882,
lines 311 and 328–337. -/
def charge : SignMode V E → ℤˣ
  | .inl i => i.2.elim
  | .inr (.inl i) => i.2
  | .inr (.inr i) => -i.2

/-- **The corrected rule**: the staggering sign once, and the opposite phases for `k_+` and
`k_-`. -/
def correctedSign (s : V → ℤˣ) (x : V) (σ : ℤˣ) : ℤˣ :=
  s x * σ

/-- **The state of the source, with the corrected signs, as an instance of the general state**, on
a finite graph on whose links the signs `s` alternate, for matrices `T x` that couple modes of
opposite charges. Source: arXiv:2008.00882, lines 285–398. -/
def state {s : V → ℤˣ} (hs : ∀ e, s (Λ.dst e) = -s (Λ.src e)) (χ : G →* Circle)
    (T : ∀ x, Matrix (VertexSignMode Λ x) (VertexSignMode Λ x) ℂ)
    (hT : ∀ x i j, T x i j ≠ 0 → charge j.val = -charge i.val) (β : E → ℂ) :
    FermionicPEPS Λ (fun _ : V ↦ diagonalRep fun _ : Empty ↦ (1 : G →* Circle))
      (gaugingRep Λ χ (correctedSign s))
      fun e ↦ diagonalRep fun τ : ℤˣ ↦ χ ^ (-((s (Λ.dst e) * -τ : ℤˣ) : ℤ)) :=
  gaussian T (fun e ↦ bond (β e))
    (fun x g ↦ by
      refine (vertexRep_diagonalRep_iff x g _).mpr fun i j hij ↦ ?_
      have hq : charge j.val = -charge i.val := by
        by_cases h1 : T x i j = 0
        · have h2 : T x j i ≠ 0 := fun h2 ↦ hij (by simp [h1, h2])
          rw [hT x j i h2, neg_neg]
        · exact hT x i j h1
      have hc : ∀ i : VertexSignMode Λ x, modeChar (fun _ _ ↦ (1 : G →* Circle))
          (fun e σ ↦ χ ^ (-((correctedSign s (Λ.src e) σ : ℤˣ) : ℤ)))
          (fun e τ ↦ χ ^ (-((s (Λ.dst e) * -τ : ℤˣ) : ℤ))) i.val =
            χ ^ (-((s x * charge i.val : ℤˣ) : ℤ)) := by
        rintro ⟨i | i | i, hi⟩
        · exact i.2.elim
        · obtain rfl : Λ.src i.1 = x := hi
          rfl
        · obtain rfl : Λ.dst i.1 = x := hi
          rfl
      rw [hc, hc, hq, ← MonoidHom.mul_apply, ← _root_.zpow_add]
      simp)
    (fun e g ↦ by
      refine (linkRep_diagonalRep_iff e g _).mpr fun i j hij ↦ ?_
      rcases i with σ | σ <;> rcases j with τ | τ
      · simp [bond] at hij
      · have h : τ = -σ := by
          by_contra h
          simp [bond, h] at hij
        subst h
        change (χ ^ (-((correctedSign s (Λ.src e) σ : ℤˣ) : ℤ))) g *
          (χ ^ (-((s (Λ.dst e) * -(-σ) : ℤˣ) : ℤ))) g = 1
        rw [hs, ← MonoidHom.mul_apply, ← _root_.zpow_add]
        simp [correctedSign]
      · have h : σ = -τ := by
          by_contra h
          simp [bond, h] at hij
        subst h
        change (χ ^ (-((s (Λ.dst e) * -(-τ) : ℤˣ) : ℤ))) g *
          (χ ^ (-((correctedSign s (Λ.src e) τ : ℤˣ) : ℤ))) g = 1
        rw [hs, ← MonoidHom.mul_apply, ← _root_.zpow_add]
        simp [correctedSign]
      · simp [bond] at hij)

variable {s : V → ℤˣ} {hs : ∀ e, s (Λ.dst e) = -s (Λ.src e)} {χ : G →* Circle}
  {T : ∀ x, Matrix (VertexSignMode Λ x) (VertexSignMode Λ x) ℂ}
  {hT : ∀ x i j, T x i j ≠ 0 → charge j.val = -charge i.val} {β : E → ℂ}

/-- The wave function is the vacuum amplitude of the general state in the background field. -/
theorem waveFunction_eq_backgroundState (g : E → G) :
    waveFunction Λ χ (correctedSign s) T (fun e ↦ bond (β e)) g =
      fockInner _ 1 ((state hs χ T hT β).backgroundState g) := by
  have h : (state hs χ T hT β).backgroundState g = prodVec
      (contract (bondState (gaugedBond (gaugingRep Λ χ (correctedSign s)) (fun e ↦ bond (β e)) g))
        (vertexState Λ T)) (bondState fun e ↦ bond (β e)) := gaussian_backgroundState g
  rw [waveFunction_eq, h, ← prodVec_one_one, fockInner_prodVec,
    show fockInner _ 1 (bondState fun e ↦ bond (β e)) = 1 from fockInner_one_gaussianState _,
    mul_one]

include hs hT in
/-- **The wave function with the corrected signs is gauge invariant**: `Ψ(𝒢') = Ψ(𝒢)` for
`𝒢'(ℓ) = k(src ℓ) 𝒢(ℓ) k(dst ℓ)⁻¹`. Source, corrected: arXiv:2008.00882, lines 398–432. -/
theorem waveFunction_gaugeAct (k : V → G) (g : E → G) :
    waveFunction Λ χ (correctedSign s) T (fun e ↦ bond (β e)) (GroupElement.gaugeAct (Λ := Λ) k g) =
      waveFunction Λ χ (correctedSign s) T (fun e ↦ bond (β e)) g := by
  have h : matterAct (r := fun _ : E ↦ ℤˣ) (s := fun _ : E ↦ ℤˣ)
      (fun _ : V ↦ diagonalRep fun _ : Empty ↦ (1 : G →* Circle)) k = 1 := by
    rw [matterAct_apply, ← map_one modeAct]
    congr 1
  rw [waveFunction_eq_backgroundState (hs := hs) (hT := hT),
    waveFunction_eq_backgroundState (hs := hs) (hT := hT), ← matterAct_backgroundState, h]
  rfl

/-- **The gauged state `Σ_𝒢 |𝒢⟩ ⊗ |ψ(𝒢)⟩` satisfies the Gauss laws**, for a finite group, as `ℤ_N`:
the general theorem on this instance. The component of the state on the vacuum of the fermions is
the wave function. Source, corrected: arXiv:2008.00882, lines 285–306 and 398–432. -/
theorem state_gaugedState_mem_physical [Fintype G] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (D : G →* Matrix κ κ ℂ) :
    (state hs χ T hT β).gaugedState ∈ (system (fun _ : E ↦ ℤˣ) (fun _ : E ↦ ℤˣ) D Λ
      fun _ : V ↦ diagonalRep fun _ : Empty ↦ (1 : G →* Circle)).physical :=
  gaugedState_mem_physical D (state hs χ T hT β)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem continuous_gaugingRep [TopologicalSpace G] (hχ : Continuous χ) (w : V → ℤˣ → ℤˣ) (e : E) :
    Continuous (gaugingRep Λ χ w e) :=
  Continuous.matrix_diagonal <| continuous_pi fun _ ↦
    continuous_subtypeVal.comp (hχ.zpow _)

open MeasureTheory in
/-- **The gauged state of a compact group**, as `U(1)`, satisfies the Gauss laws, in the space of
square integrable functions of the gauge field. Source, corrected: arXiv:2008.00882, lines 285–306
and 398–432. -/
theorem state_gaugedStateL2_mem_physical [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {κ : Type*} [Fintype κ] [DecidableEq κ] {D : G →* Matrix κ κ ℂ}
    (hD : Continuous D) (hχ : Continuous χ) :
    (state hs χ T hT β).gaugedStateL2 μ
        (continuous_gaugingRep hχ _) ∈
      (compactSystem (fun _ : E ↦ ℤˣ) (fun _ : E ↦ ℤˣ) Λ
        (fun _ : V ↦ diagonalRep fun _ : Empty ↦ (1 : G →* Circle)) μ hD).physical :=
  gaugedStateL2_mem_physical (state hs χ T hT β) μ hD _

/-! ### The square torus -/

variable {L : ℕ}

/-- On the torus the charges are those of `LGT.FermionicPEPS.PureGauge.charge`. -/
theorem charge_eq_pureGaugeCharge (i : PureGauge.TorusMode L) : charge i = PureGauge.charge i := by
  rcases i with i | i | i
  · exact i.2.elim
  · rfl
  · rfl

/-- The matrix `Σ_{ij} T_{ij} a†_i b†_j` of a vertex of the torus couples modes of opposite
charges. Source: arXiv:2008.00882, lines 311 and 343–348. -/
theorem charge_eq_neg_of_vertexMatrix_ne_zero {T : Matrix (Fin 4) (Fin 4) ℂ}
    {x : ZMod L × ZMod L} {i j : VertexSignMode (squareTorus L) x}
    (h : PureGauge.vertexMatrix T x i j ≠ 0) : charge j.val = -charge i.val := by
  rw [charge_eq_pureGaugeCharge, charge_eq_pureGaugeCharge]
  by_cases h' : PureGauge.charge i.val = -1 ∧ PureGauge.charge j.val = 1
  · rw [h'.1, h'.2, neg_neg]
  · exact absurd (ite_eq_right h') h

/-- The factors of the bonds: `l†_± r†_∓` for horizontal and `u†_± d†_∓` for vertical links.
Source: arXiv:2008.00882, lines 382–398. -/
def torusBond (e : (ZMod L × ZMod L) × Bool) : ℂ :=
  if e.2 then 1 else -1

variable [NeZero L]

/-- **The wave function of the source on the torus**, with the matrix `T(y, z)`, for a rule of the
signs of the gauging operators. Source: arXiv:2008.00882, lines 302–398 and 711–715. -/
def torusWaveFunction (χ : G →* Circle) (w : ZMod L × ZMod L → ℤˣ → ℤˣ) (y z : ℂ)
    (g : (ZMod L × ZMod L) × Bool → G) : ℂ :=
  waveFunction (squareTorus L) χ w (PureGauge.vertexMatrix (VirtualGaussLaw.fiducialMatrix y z))
    (fun e ↦ bond (torusBond e)) g

/-- **The wave function of the source is gauge invariant with the corrected signs**, for a torus
with alternating signs `s`, that is of even size. Source, corrected: arXiv:2008.00882, lines
398–432. -/
theorem torusWaveFunction_gaugeAct {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∀ e, s ((squareTorus L).dst e) = -s ((squareTorus L).src e)) (χ : G →* Circle) (y z : ℂ)
    (k : ZMod L × ZMod L → G) (g : (ZMod L × ZMod L) × Bool → G) :
    torusWaveFunction χ (correctedSign s) y z (GroupElement.gaugeAct (Λ := squareTorus L) k g) =
      torusWaveFunction χ (correctedSign s) y z g :=
  waveFunction_gaugeAct (hs := hs)
    (hT := fun _ _ _ h ↦ charge_eq_neg_of_vertexMatrix_ne_zero h) k g

end GaussianZN

end LGT

end
