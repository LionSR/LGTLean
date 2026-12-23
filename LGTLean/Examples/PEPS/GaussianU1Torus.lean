/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.FermionicU1Rotation
import LGTLean.Examples.PEPS.GaussianU1
import LGTLean.Gauge.Lattices.SquareTorusSymmetry
import LGTLean.States.PEPS.Fermionic.GaussianSymmetry
import LGTLean.States.PEPS.Fermionic.SymmetryCompact

/-!
# The Gaussian `U(1)` state of staggered fermions on the square torus and its lattice symmetries

Every vertex of the square torus carries one matter mode `ψ`, and every end of a link two virtual
modes `α_±`. The fiducial states are `exp(Σ_{ij} T_{ij} a_i† b_j†) |Ω⟩`, with `a` and `b` exchanged
between the two sublattices, and the bonds are projected on
`exp(Σ_σ l_σ†(x+e₁) r_σ†(x)) |Ω⟩` and `exp(Σ_σ u_σ†(x) d_σ†(x+e₂)) |Ω⟩`. This is an instance of
the general Gaussian state with symmetry `U(1)`, `LGT.FermionicPEPS.GaugedU1.gaussian`, so that its
gauging, its norm and its Wilson loops are those of the general theory. The file proves the lattice
symmetries of the fermionic state and of the gauged state on a torus of even length `L`.

* **Rotation.** If the fiducial states are fixed by the rotation of their nine modes, which holds
  exactly for the matrices `T` of Statement `lemma:rot`
  (`LGT.FermionicPEPS.U1.rotation_one_fiducial_iff`), the state on the torus is invariant
  (`LGT.FermionicPEPS.StaggeredU1.rotation_ungauged`), and so is the gauged state
  (`LGT.FermionicPEPS.StaggeredU1.rotation_gaugedState`). The change of modes is the source's
  `U_R† U_p†`, over the clockwise rotation `R = Λ⁻¹`, which reverses the horizontal links.
* **Translation and charge conjugation.** The exchange of the signs of the virtual modes carries
  the fiducial state of one sublattice to that of the other for *every* matrix `T`. A translation
  between the sublattices is therefore a symmetry of the fermionic state for every `T`
  (`LGT.FermionicPEPS.StaggeredU1.translation_ungauged`), and with the inversion of the electric
  field one of the gauged state (`LGT.FermionicPEPS.StaggeredU1.translation_gaugedState`). The
  condition `τ_{ij} = -τ_{ji}` that the source imposes for this purpose (`eqtau`, lines 637–640) is
  sufficient and not necessary; see `docs/paper-gaps/zbwc15_translation_condition.tex`.

**Local fix (sign of the rotated electric field):** the rule `bosrot` (lines 1328–1332) for the
rotation of the gauge field has to invert the electric field of the links that the rotation
reverses; as printed it does not, and the gauged state is not invariant under the printed
operation. See `docs/paper-gaps/zbwc15_rotation_electric_field.tex`.

The factors `1/2` of the source's bond states are left out: they multiply the state by a number.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 103–262, 460–532,
612–662, 1312–1350 and 1472–1500.

## Main definitions

* `LGT.FermionicPEPS.StaggeredU1.state` — the fermionic projected entangled pair state.
* `LGT.FermionicPEPS.StaggeredU1.gaugedState` — the gauged state in `L²(U(1)^E; Λ)`.
* `LGT.FermionicPEPS.StaggeredU1.stagger` — the staggering sign.

## Main results

* `LGT.FermionicPEPS.StaggeredU1.isSymmetry_rotation`,
  `LGT.FermionicPEPS.StaggeredU1.isSymmetry_translation` — the symmetries for any staggering.
* `LGT.FermionicPEPS.StaggeredU1.gaugedState_translationForm` — the final Statement of the source.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

/-! ### The matrix of a vertex -/

/-- The matrix of the pairing `Σ_{ij} T_{ij} a_i† b_j†` in the nine modes at a vertex, with `a` the
five modes of the charge of the matter mode and `b` the four modes of the opposite charge. Source:
arXiv:1507.08837, `eqA`, lines 301–337. -/
def pairMatrix (s : ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Matrix (U1.Mode (Fin 2) (Fin 2)) (U1.Mode (Fin 2) (Fin 2)) ℂ :=
  (1 : Matrix _ _ ℂ).submatrix id (U1.sameModes s) * T *
    ((1 : Matrix _ _ ℂ).submatrix id (U1.oppModes s))ᵀ

/-- The fiducial state is the Gaussian state of the matrix of the vertex. -/
theorem exp_pairingOf_eq_gaussianState (s : ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    IsNilpotent.exp (pairingOf (U1.sameModes s) (U1.oppModes s) T) 1 =
      gaussianState (pairMatrix s T) := by
  rw [pairingOf_eq_quadratic]
  rfl

theorem pairMatrix_apply (s : ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (m m' : U1.Mode (Fin 2) (Fin 2)) :
    pairMatrix s T m m' =
      ∑ i, ∑ j, if m = U1.sameModes s i ∧ m' = U1.oppModes s j then T i j else 0 := by
  rw [pairMatrix, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [submatrix_apply, transpose_apply, id, Matrix.one_apply]
  by_cases h : m = U1.sameModes s i <;> by_cases h' : m' = U1.oppModes s j <;> simp [h, h']

/-- The matrix of a vertex pairs modes of opposite charges. -/
theorem weight_add_weight_eq_zero {s : ℤˣ} {T : Matrix (Fin 5) (Fin 4) ℂ}
    {m m' : U1.Mode (Fin 2) (Fin 2)} (h : pairMatrix s T m m' ≠ 0) :
    ((U1.weight s m : ℤˣ) : ℤ) + (U1.weight s m' : ℤˣ) = 0 := by
  rw [pairMatrix_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨rfl, rfl⟩ : m = U1.sameModes s i ∧ m' = U1.oppModes s j := by
    by_contra h'
    exact hj (ite_eq_right h')
  clear h hi hj
  revert s i j
  decide

/-- The exchange of the positive and the negative virtual modes for `ε = -1`. Source:
arXiv:1507.08837, lines 614–618. -/
def flip (ε : ℤˣ) : U1.Mode (Fin 2) (Fin 2) → U1.Mode (Fin 2) (Fin 2)
  | .psi => .psi
  | .out o σ => .out o (ε * σ)
  | .inc i σ => .inc i (ε * σ)

/-- **The exchange of the signs of the virtual modes exchanges the two sublattices**, for every
matrix `T`. -/
theorem pairMatrix_flip (ε s : ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (m m' : U1.Mode (Fin 2) (Fin 2)) :
    pairMatrix (ε * s) T (flip ε m) (flip ε m') = pairMatrix s T m m' := by
  have h1 : ∀ (ε s : ℤˣ) m i, flip ε m = U1.sameModes (ε * s) i ↔ m = U1.sameModes s i := by
    decide
  have h2 : ∀ (ε s : ℤˣ) m j, flip ε m = U1.oppModes (ε * s) j ↔ m = U1.oppModes s j := by
    decide
  simp only [pairMatrix_apply, h1, h2]

/-- **The matrix of a rotation-invariant fiducial state** is invariant under the permutation of the
modes with phases. Source: arXiv:1507.08837, `rotcond`, lines 536–569. -/
theorem pairMatrix_rotMode {s : ℤˣ} {T : Matrix (Fin 5) (Fin 4) ℂ} {ηp ηl ηr ηu ηd : ℂ}
    (h : secondQ (U1.rotation ηp ηl ηr ηu ηd)
        (IsNilpotent.exp (pairingOf (U1.sameModes s) (U1.oppModes s) T) 1) =
      IsNilpotent.exp (pairingOf (U1.sameModes s) (U1.oppModes s) T) 1)
    (m m' : U1.Mode (Fin 2) (Fin 2)) :
    pairMatrix s T (U1.rotMode m) (U1.rotMode m') - pairMatrix s T (U1.rotMode m') (U1.rotMode m) =
      U1.rotPhase ηp ηl ηr ηu ηd m * U1.rotPhase ηp ηl ηr ηu ηd m' *
        (pairMatrix s T m m' - pairMatrix s T m' m) := by
  rw [exp_pairingOf_eq_gaussianState, secondQ_gaussianState_eq_iff] at h
  have hinj : ∀ m k, U1.rotMode m = U1.rotMode k ↔ k = m := by decide
  have h1 := congrFun (congrFun h (U1.rotMode m)) (U1.rotMode m')
  rw [Matrix.sub_apply, transpose_apply] at h1
  rw [← h1, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, U1.rotation, of_apply, hinj, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply]
  ring

/-! ### The state on the torus -/

variable {L : ℕ}

/-- The modes: the matter mode at every vertex and two virtual modes, of signs `±1`, at each end of
every link. Source: arXiv:1507.08837, lines 114–137. -/
abbrev TorusMode (L : ℕ) : Type _ :=
  Mode (fun _ : ZMod L × ZMod L ↦ Unit) (fun _ : (ZMod L × ZMod L) × Bool ↦ ℤˣ) fun _ ↦ ℤˣ

set_option synthInstance.maxSize 1000 in
-- The three summands of the modes exceed the default size of the instance problem.
instance : DecidableEq (TorusMode L) := inferInstance

/-- The leg of a link at its source, `0 = r` or `1 = u`, and at its target, `0 = l` or `1 = d`. -/
def leg : Bool → Fin 2
  | false => 0
  | true => 1

/-- The mode at a vertex to which a mode of the torus corresponds. -/
def label : TorusMode L → U1.Mode (Fin 2) (Fin 2)
  | .inl _ => .psi
  | .inr (.inl i) => .out (leg i.1.2) i.2
  | .inr (.inr i) => .inc (leg i.1.2) i.2

/-- The matrix of the vertex `x`, with the staggering sign `s x`. Source: arXiv:1507.08837, `fst`
and Statement `th:gauss`. -/
def vertexMatrix (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) (x : ZMod L × ZMod L) :
    Matrix (VertexMode (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L) x)
      (VertexMode (fun _ ↦ Unit) (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L) x) ℂ :=
  of fun i j ↦ pairMatrix (s x) T (label i.val) (label j.val)

/-- **The matrix of a bond**: `Σ_σ l_σ†(x + e₁) r_σ†(x)` for a horizontal link and
`Σ_σ u_σ†(x) d_σ†(x + e₂)` for a vertical one. Source: arXiv:1507.08837, lines 154–163. -/
def bondMatrix (e : (ZMod L × ZMod L) × Bool) : Matrix (ℤˣ ⊕ ℤˣ) (ℤˣ ⊕ ℤˣ) ℂ :=
  fromBlocks 0 ((if e.2 then 1 else -1 : ℂ) • (1 : Matrix ℤˣ ℤˣ ℂ)) 0 0

theorem bondMatrix_inl_inr (e : (ZMod L × ZMod L) × Bool) (σ τ : ℤˣ) :
    bondMatrix e (.inl σ) (.inr τ) = if σ = τ then (if e.2 then 1 else -1 : ℂ) else 0 := by
  change (if e.2 then 1 else -1 : ℂ) * (1 : Matrix ℤˣ ℤˣ ℂ) σ τ = _
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]

@[simp]
theorem bondMatrix_inr (e : (ZMod L × ZMod L) × Bool) (σ : ℤˣ) (j : ℤˣ ⊕ ℤˣ) :
    bondMatrix e (.inr σ) j = 0 := by
  rcases j with j | j <;> rfl

@[simp]
theorem bondMatrix_inl_inl (e : (ZMod L × ZMod L) × Bool) (σ τ : ℤˣ) :
    bondMatrix e (.inl σ) (.inl τ) = 0 :=
  rfl

private theorem modeCharge_eq (s : ZMod L × ZMod L → ℤˣ) (i : TorusMode L) :
    GaugedU1.modeCharge (fun x _ ↦ -((s x : ℤˣ) : ℤ)) (fun _ σ ↦ ((σ : ℤˣ) : ℤ))
      (fun _ σ ↦ -((σ : ℤˣ) : ℤ)) i =
        ((U1.weight (s (modeVertex (squareTorus L) i)) (label i) : ℤˣ) : ℤ) := by
  rcases i with i | i | i <;> simp [GaugedU1.modeCharge, U1.weight, label, modeVertex]

variable [NeZero L]

/-- **The fermionic state with global `U(1)` symmetry on the square torus**, for the matrix `T` of
the fiducial states and the staggering signs `s`. The matter mode at `x` has the charge `-s(x)`,
the virtual modes `r_σ`, `u_σ` the charge `σ` and `l_σ`, `d_σ` the charge `-σ`, as in the virtual
Gauss operator. Source: arXiv:1507.08837, `globPEPS`, lines 114–178 and 268–361. -/
def state (s : ZMod L × ZMod L → ℤˣ) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    FermionicPEPS (squareTorus L) (fun x ↦ GaugedU1.chargeRep fun _ : Unit ↦ -((s x : ℤˣ) : ℤ))
      (fun _ ↦ GaugedU1.chargeRep fun σ : ℤˣ ↦ (σ : ℤ))
      fun _ ↦ GaugedU1.chargeRep fun σ : ℤˣ ↦ -(σ : ℤ) :=
  GaugedU1.gaussian (vertexMatrix s T) bondMatrix
    (fun x i j h ↦ by
      rw [modeCharge_eq, modeCharge_eq, i.property, j.property]
      exact weight_add_weight_eq_zero h)
    (fun e i j h ↦ by
      rcases i with σ | σ <;> rcases j with τ | τ
      · simp at h
      · have : σ = τ := by
          by_contra hne
          exact h (by rw [bondMatrix_inl_inr, ite_eq_right hne])
        subst this
        simp
      · simp at h
      · simp at h)

/-! ### Rotations -/

/-- The change of signs of the virtual modes in the rotation: `r_σ ↦ d_{-σ}`, `l_σ ↦ u_{-σ}`,
`u_σ ↦ r_σ`, `d_σ ↦ l_σ`. Source: arXiv:1507.08837, `virtrot`, lines 465–477. -/
def rotSign (e : (ZMod L × ZMod L) × Bool) : Equiv.Perm ℤˣ :=
  if e.2 then 1 else Equiv.neg ℤˣ

omit [NeZero L] in
theorem label_rotation (i : TorusMode L) :
    label (isoModes (squareTorusRotation L) rotSign i) = U1.rotMode (label i) := by
  rcases i with i | ⟨⟨x, _ | _⟩, σ⟩ | ⟨⟨x, _ | _⟩, σ⟩ <;> rfl

/-- The images of the virtual modes of a link among those of the rotated link. -/
def rotBond (b : Bool) : ℤˣ ⊕ ℤˣ → ℤˣ ⊕ ℤˣ :=
  if b then id else Sum.elim (fun σ ↦ .inr (-σ)) fun σ ↦ .inl (-σ)

omit [NeZero L] in
theorem isoModes_rotation_linkIncl (e : (ZMod L × ZMod L) × Bool) (i : ℤˣ ⊕ ℤˣ) :
    isoModes (N := Unit) (squareTorusRotation L) rotSign (linkIncl e i) =
      linkIncl ((squareTorusRotation L).link e) (rotBond e.2 i) := by
  rcases e with ⟨x, _ | _⟩ <;> rcases i with σ | σ <;> rfl

/-- **The rotation is a symmetry of the state on the torus** if it fixes the fiducial states and
the staggering signs, for phases with `η_uη_d = 1` and `η_rη_l = -1`. The change of modes is the
source's `U_R† U_p†`, over the clockwise rotation. Source: arXiv:1507.08837, `virtrot`, `projrot`
and Statement `lemma:rot`, lines 460–532. -/
theorem isSymmetry_rotation {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∀ x, s ((squareTorusRotation L).vertex x) = s x) {T : Matrix (Fin 5) (Fin 4) ℂ}
    {ηp ηl ηr ηu ηd : ℂ} (hη : ∀ m, star (U1.rotPhase ηp ηl ηr ηu ηd m) *
      U1.rotPhase ηp ηl ηr ηu ηd m = 1) (hud : ηu * ηd = 1) (hrl : ηr * ηl = -1)
    (hT : ∀ σ : ℤˣ, secondQ (U1.rotation ηp ηl ηr ηu ηd)
        (IsNilpotent.exp (pairingOf (U1.sameModes σ) (U1.oppModes σ) T) 1) =
      IsNilpotent.exp (pairingOf (U1.sameModes σ) (U1.oppModes σ) T) 1) :
    IsSymmetry (squareTorusRotation L) (MonoidHom.id Circle) (state s T) (state s T)
      (monomial (isoModes (squareTorusRotation L) rotSign : Equiv.Perm (TorusMode L))
        fun i ↦ U1.rotPhase ηp ηl ηr ηu ηd (label i)) (fun _ ↦ 1) fun _ ↦ 1 := by
  refine GaugedU1.isSymmetry_gaussian (fun i ↦ hη _) (modeVertex_isoModes _ _)
    (modeEnd_isoModes _ _) ?_ _ _ _ _ (fun x i j i' j' hi hj ↦ ?_) fun e i j i' j' hi hj ↦ ?_
  · rintro ⟨x, _ | _⟩ σ h
    · change h ^ (-((-σ : ℤˣ) : ℤ)) = h ^ (σ : ℤ)
      rw [Units.val_neg, neg_neg]
    · rfl
  · simp only [vertexMatrix, of_apply]
    rw [hi, hj, label_rotation, label_rotation, hs]
    exact pairMatrix_rotMode (hT _) _ _
  · obtain rfl := injective_linkIncl _ (hi.trans (isoModes_rotation_linkIncl e i))
    obtain rfl := injective_linkIncl _ (hj.trans (isoModes_rotation_linkIncl e j))
    rcases e with ⟨x, _ | _⟩ <;> rcases i with σ | σ <;> rcases j with τ | τ
    · simp [rotBond]
    · have h : bondMatrix ((squareTorusRotation L).link (x, false)) (.inr (-σ)) (.inl (-τ)) -
          bondMatrix ((squareTorusRotation L).link (x, false)) (.inl (-τ)) (.inr (-σ)) =
          ηd * ηu * (bondMatrix (x, false) (.inl σ) (.inr τ) -
            bondMatrix (x, false) (.inr τ) (.inl σ)) := by
        rw [mul_comm ηd, hud]
        simp only [bondMatrix_inl_inr, bondMatrix_inr, squareTorusRotation, neg_inj, eq_comm]
        split_ifs <;> simp_all
      exact h
    · have h : bondMatrix ((squareTorusRotation L).link (x, false)) (.inl (-σ)) (.inr (-τ)) -
          bondMatrix ((squareTorusRotation L).link (x, false)) (.inr (-τ)) (.inl (-σ)) =
          ηu * ηd * (bondMatrix (x, false) (.inr σ) (.inl τ) -
            bondMatrix (x, false) (.inl τ) (.inr σ)) := by
        rw [hud]
        simp only [bondMatrix_inl_inr, bondMatrix_inr, squareTorusRotation, neg_inj, eq_comm]
        split_ifs <;> simp_all
      exact h
    · simp [rotBond]
    · simp [rotBond]
    · have h : bondMatrix ((squareTorusRotation L).link (x, true)) (.inl σ) (.inr τ) -
          bondMatrix ((squareTorusRotation L).link (x, true)) (.inr τ) (.inl σ) =
          ηr * ηl * (bondMatrix (x, true) (.inl σ) (.inr τ) -
            bondMatrix (x, true) (.inr τ) (.inl σ)) := by
        rw [hrl]
        simp [bondMatrix_inl_inr, squareTorusRotation]
      exact h
    · have h : bondMatrix ((squareTorusRotation L).link (x, true)) (.inr σ) (.inl τ) -
          bondMatrix ((squareTorusRotation L).link (x, true)) (.inl τ) (.inr σ) =
          ηl * ηr * (bondMatrix (x, true) (.inr σ) (.inl τ) -
            bondMatrix (x, true) (.inl τ) (.inr σ)) := by
        rw [mul_comm ηl, hrl]
        simp [bondMatrix_inl_inr, squareTorusRotation]
      exact h
    · simp [rotBond]

/-! ### Translations and charge conjugation -/

omit [NeZero L] in
theorem label_translation (v : ZMod L × ZMod L) (ε : ℤˣ) (i : TorusMode L) :
    label (isoModes (squareTorusTranslation L v) (fun _ ↦ Equiv.mulLeft ε) i) =
      flip ε (label i) := by
  rcases i with i | ⟨⟨x, _ | _⟩, σ⟩ | ⟨⟨x, _ | _⟩, σ⟩ <;> rfl

/-- **The automorphism of `U(1)`** `z ↦ z^ε`: the identity for `ε = 1` and the charge conjugation
`z ↦ z⁻¹` for `ε = -1`. -/
def signAut (ε : ℤˣ) : Circle ≃ₜ* Circle where
  toFun z := z ^ (ε : ℤ)
  invFun z := z ^ (ε : ℤ)
  left_inv z := by
    change (z ^ (ε : ℤ)) ^ (ε : ℤ) = z
    rw [← _root_.zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  right_inv z := by
    change (z ^ (ε : ℤ)) ^ (ε : ℤ) = z
    rw [← _root_.zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  map_mul' z w := mul_zpow z w _
  continuous_toFun := continuous_zpow _
  continuous_invFun := continuous_zpow _

/-- **Translations and charge conjugation are symmetries of the state on the torus, for every
matrix `T`**: a translation that multiplies the staggering signs by `ε`, together with the exchange
of the positive and the negative virtual modes and the charge conjugation of `U(1)` if `ε = -1`.
Source: arXiv:1507.08837, lines 612–640, where `T` is restricted by `eqtau`. -/
theorem isSymmetry_translation {s : ZMod L × ZMod L → ℤˣ} {v : ZMod L × ZMod L} {ε : ℤˣ}
    (hs : ∀ x, s (x + v) = ε * s x) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    IsSymmetry (squareTorusTranslation L v) ((signAut ε).toMulEquiv : Circle →* Circle)
      (state s T) (state s T)
      (monomial (isoModes (squareTorusTranslation L v) fun _ ↦ Equiv.mulLeft ε :
        Equiv.Perm (TorusMode L)) fun _ ↦ 1)
      (fun _ ↦ 1) fun _ ↦ 1 := by
  refine GaugedU1.isSymmetry_gaussian (fun i ↦ by simp) (modeVertex_isoModes _ _)
    (modeEnd_isoModes _ _) ?_ _ _ _ _ (fun x i j i' j' hi hj ↦ ?_) fun e i j i' j' hi hj ↦ ?_
  · intro e σ h
    change (h ^ (ε : ℤ)) ^ ((ε * σ : ℤˣ) : ℤ) = h ^ (σ : ℤ)
    rw [← _root_.zpow_mul, ← Units.val_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  · simp only [vertexMatrix, of_apply]
    have hx : s ((squareTorusTranslation L v).vertex x) = ε * s x := hs x
    rw [hi, hj, label_translation, label_translation, hx, pairMatrix_flip, pairMatrix_flip,
      one_mul, one_mul]
  · have h : ∀ i : ℤˣ ⊕ ℤˣ, isoModes (N := Unit) (squareTorusTranslation L v)
        (fun _ ↦ Equiv.mulLeft ε) (linkIncl e i) =
          linkIncl ((squareTorusTranslation L v).link e) (Sum.map (ε * ·) (ε * ·) i) := by
      rintro (σ | σ) <;> rfl
    obtain rfl := injective_linkIncl _ (hi.trans (h i))
    obtain rfl := injective_linkIncl _ (hj.trans (h j))
    have he : ((squareTorusTranslation L v).link e).2 = e.2 := rfl
    rcases i with σ | σ <;> rcases j with τ | τ <;>
      simp [bondMatrix_inl_inr, he]

/-! ### The staggered state -/

/-- **The staggering sign** `s_x = (-1)^{x₁+x₂}` on a torus of even length. Source:
arXiv:1507.08837, lines 107–110. -/
def stagger (hL : 2 ∣ L) (x : ZMod L × ZMod L) : ℤˣ :=
  if ZMod.castHom hL (ZMod 2) (x.1 + x.2) = 0 then 1 else -1

omit [NeZero L] in
theorem stagger_rotation (hL : 2 ∣ L) (x : ZMod L × ZMod L) :
    stagger hL ((squareTorusRotation L).vertex x) = stagger hL x := by
  change (if ZMod.castHom hL (ZMod 2) (x.2 + -x.1) = 0 then (1 : ℤˣ) else -1) = _
  rw [stagger, map_add, map_add, map_neg]
  generalize ZMod.castHom hL (ZMod 2) x.1 = a
  generalize ZMod.castHom hL (ZMod 2) x.2 = b
  revert a b
  decide

omit [NeZero L] in
theorem stagger_add (hL : 2 ∣ L) (x v : ZMod L × ZMod L) :
    stagger hL (x + v) = stagger hL v * stagger hL x := by
  rw [stagger, stagger, stagger, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, map_add,
    map_add]
  generalize ZMod.castHom hL (ZMod 2) x.1 = a
  generalize ZMod.castHom hL (ZMod 2) x.2 = b
  generalize ZMod.castHom hL (ZMod 2) v.1 = c
  generalize ZMod.castHom hL (ZMod 2) v.2 = d
  revert a b c d
  decide

variable (L) in
/-- The rotation of the matter modes, `ψ†_x ↦ η_p ψ†_{Rx}` with `R` the clockwise rotation: the
operator `U_p†` of the source. Source: arXiv:1507.08837, `physrot`, lines 209–214. -/
def matterRotation (ηp : ℂ) : Matrix (TorusMode L) (TorusMode L) ℂ :=
  fromBlocks (monomial (isoPhysical Unit (squareTorusRotation L)) fun _ ↦ ηp) 0 0 1

/-- The translation of the matter modes, `ψ†_x ↦ ψ†_{x+v}`. Source: arXiv:1507.08837, `Transop`,
lines 186–191. -/
def matterTranslation (v : ZMod L × ZMod L) : Matrix (TorusMode L) (TorusMode L) ℂ :=
  fromBlocks (monomial (isoPhysical Unit (squareTorusTranslation L v)) fun _ ↦ 1) 0 0 1

private theorem star_mul_self_of_pow_four {ηp : ℂ} (hp : ηp ^ 4 = -1) : star ηp * ηp = 1 := by
  have h : ‖ηp‖ = 1 := by
    have h1 : ‖ηp‖ ^ 4 = 1 := by rw [← norm_pow, hp, norm_neg, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h1
  rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

/-- The rotation of the staggered state with the matrix of Statement `lemma:rot`, as a symmetry
whose change of modes is block diagonal. -/
private theorem isSymmetry_stagger_rotation (hL : 2 ∣ L) {ηp : ℂ} (hp : ηp ^ 4 = -1)
    (t x y z w : ℂ) :
    ∃ Q, IsSymmetry (squareTorusRotation L) (MonoidHom.id Circle)
      (state (stagger hL) (U1.rotForm ηp 1 1 t x y z w))
      (state (stagger hL) (U1.rotForm ηp 1 1 t x y z w))
      (fromBlocks (monomial (isoPhysical Unit (squareTorusRotation L)) fun _ ↦ ηp) 0 0 Q :
        Matrix (TorusMode L) (TorusMode L) ℂ) (fun _ ↦ 1) fun _ ↦ 1 := by
  have h := isSymmetry_rotation (L := L) (stagger_rotation hL)
    (T := U1.rotForm ηp 1 1 t x y z w) (ηp := ηp) (ηl := -1) (ηr := 1) (ηu := 1) (ηd := 1)
    (fun m ↦ by
      rcases m with _ | ⟨o, σ⟩ | ⟨o, σ⟩
      · exact star_mul_self_of_pow_four hp
      · fin_cases o <;> simp [U1.rotPhase]
      · fin_cases o <;> simp [U1.rotPhase])
    (one_mul 1) (one_mul _)
    fun σ ↦ (U1.rotation_one_fiducial_iff σ hp _).mpr
      ⟨t, x, y, z, w, U1.rotForm_one_one ηp t x y z w⟩
  rw [monomial_isoModes] at h
  exact ⟨_, h⟩

/-- **The rotation of the staggered state in a background field**: `U_p† |ψ(𝒢)⟩ = |ψ(R𝒢)⟩` for the
matrices of Statement `lemma:rot`, with `R𝒢` the rotated field, inverted on the images of the
horizontal links. Source: arXiv:1507.08837, lines 498–532 and 1476–1494. -/
theorem rotation_projectedState (hL : 2 ∣ L) {ηp : ℂ} (hp : ηp ^ 4 = -1) (t x y z w : ℂ)
    (g : (ZMod L × ZMod L) × Bool → Circle) :
    secondQ (matterRotation L ηp)
        ((state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState g) =
      (state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState
        ((squareTorusRotation L).mapConfig (MonoidHom.id Circle) g) := by
  obtain ⟨Q, h⟩ := isSymmetry_stagger_rotation hL hp t x y z w
  refine (h.secondQ_projectedState g).trans ?_
  simp

/-- **Rotational invariance of the fermionic state**, Statement `lemma:rot`: for `η_p⁴ = -1`, such
as `η_p = e^{iπ/4}`, the state `|ψ(T)⟩` without gauge field is fixed by the rotation `U_p` of the
matter modes, `U_p ψ_x U_p† = η_p ψ_{Λx}` with `Λ = R⁻¹` the counterclockwise rotation, and by its
inverse `U_p†`. Source: arXiv:1507.08837, Statement `lemma:rot`, lines 498–532. -/
theorem rotation_ungauged (hL : 2 ∣ L) {ηp : ℂ} (hp : ηp ^ 4 = -1) (t x y z w : ℂ) :
    secondQ (matterRotation L ηp)ᴴ
        ((state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState 1) =
      (state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState 1 ∧
    secondQ (matterRotation L ηp)
        ((state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState 1) =
      (state (stagger hL) (U1.rotForm ηp 1 1 t x y z w)).projectedState 1 := by
  have h := rotation_projectedState hL hp t x y z w 1
  rw [Lattice.Iso.mapConfig_one] at h
  refine ⟨?_, h⟩
  have hP : (monomial (isoPhysical Unit (squareTorusRotation L)) fun _ ↦ ηp)ᴴ *
      (monomial (isoPhysical Unit (squareTorusRotation L)) fun _ ↦ ηp) = 1 :=
    mem_unitaryGroup_iff'.mp (monomial_mem_unitaryGroup _ _ fun _ ↦ star_mul_self_of_pow_four hp)
  have hU : (matterRotation L ηp)ᴴ * matterRotation L ηp = 1 := by
    rw [matterRotation, fromBlocks_conjTranspose, fromBlocks_multiply, hP]
    simp
  conv_lhs => rw [← h]
  rw [← mul_apply_eq_comp, ← secondQ_mul, hU, secondQ_one]
  rfl

private theorem isSymmetry_stagger_translation (hL : 2 ∣ L) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (v : ZMod L × ZMod L) :
    ∃ Q, IsSymmetry (squareTorusTranslation L v)
      ((signAut (stagger hL v)).toMulEquiv : Circle →* Circle)
      (state (stagger hL) T) (state (stagger hL) T)
      (fromBlocks (monomial (isoPhysical Unit (squareTorusTranslation L v)) fun _ ↦ 1) 0 0 Q :
        Matrix (TorusMode L) (TorusMode L) ℂ) (fun _ ↦ 1) fun _ ↦ 1 := by
  have h := isSymmetry_translation (L := L) (fun x ↦ stagger_add hL x v) T
  rw [monomial_isoModes] at h
  exact ⟨_, h⟩

/-- **Translational invariance of the fermionic state, for every matrix `T`**: the state `|ψ(T)⟩`
without gauge field is fixed by all translations, those that exchange the two sublattices included.
Source: arXiv:1507.08837, lines 612–656, where the condition `eqtau` is imposed on `T`. -/
theorem translation_ungauged (hL : 2 ∣ L) (T : Matrix (Fin 5) (Fin 4) ℂ) (v : ZMod L × ZMod L) :
    secondQ (matterTranslation v) ((state (stagger hL) T).projectedState 1) =
      (state (stagger hL) T).projectedState 1 := by
  obtain ⟨Q, h⟩ := isSymmetry_stagger_translation hL T v
  refine (h.secondQ_projectedState 1).trans ?_
  rw [Lattice.Iso.mapConfig_one]
  simp

/-! ### The gauged state -/

/-- **The gauged state** `|ψ_b(T)⟩` with the virtual modes projected onto their vacuum, a vector of
`L²(U(1)^E; Λ)`. Source: arXiv:1507.08837, `locPEPS`, lines 1390–1467. -/
def gaugedState (hL : 2 ∣ L) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Lp (Fock (TorusMode L)) 2 (Measure.pi fun _ : (ZMod L × ZMod L) × Bool ↦ GaugedU1.haar) :=
  ((state (stagger hL) T).memLp_projectedState GaugedU1.haar
    (fun _ ↦ GaugedU1.continuous_chargeRep _) 2).toLp (state (stagger hL) T).projectedState

/-- **Rotational invariance of the gauged state**: the rotation of the matter modes and of the gauge
field, with the group element of a horizontal link inverted on its image, fixes `|ψ_b(T)⟩` for the
matrices of Statement `lemma:rot`. Source: arXiv:1507.08837, Statement of lines 1472–1494.

**Local fix (sign of the rotated electric field):** the printed rule `bosrot` does not invert the
electric field of the links whose orientation the rotation reverses; the operator here does. See
`docs/paper-gaps/zbwc15_rotation_electric_field.tex`. -/
theorem rotation_gaugedState (hL : 2 ∣ L) {ηp : ℂ} (hp : ηp ^ 4 = -1) (t x y z w : ℂ) :
    latticeOp GaugedU1.haar (squareTorusRotation L) (ContinuousMulEquiv.refl Circle)
        (matterRotation L ηp) (gaugedState hL (U1.rotForm ηp 1 1 t x y z w)) =
      gaugedState hL (U1.rotForm ηp 1 1 t x y z w) := by
  obtain ⟨Q, h⟩ := isSymmetry_stagger_rotation hL hp t x y z w
  refine (IsSymmetry.latticeOp_projectedState GaugedU1.haar (α := ContinuousMulEquiv.refl Circle) h
    (fun _ ↦ GaugedU1.continuous_chargeRep _) fun _ ↦ GaugedU1.continuous_chargeRep _).trans ?_
  rw [Finset.prod_const_one, Finset.prod_const_one, one_mul, one_smul]
  rfl

/-- **Charge conjugation symmetry of the gauged state, for every matrix `T`**: the translation by
`v` fixes `|ψ_b(T)⟩` if it is combined, for `v` between the two sublattices, with the inversion
`z ↦ z⁻¹` of the group elements of all links, that is, of the electric field. Source:
arXiv:1507.08837, `boscc`, lines 1312–1325, and Statement of lines 1496–1500. -/
theorem translation_gaugedState (hL : 2 ∣ L) (T : Matrix (Fin 5) (Fin 4) ℂ)
    (v : ZMod L × ZMod L) :
    latticeOp GaugedU1.haar (squareTorusTranslation L v) (signAut (stagger hL v))
        (matterTranslation v) (gaugedState hL T) = gaugedState hL T := by
  obtain ⟨Q, h⟩ := isSymmetry_stagger_translation hL T v
  refine (IsSymmetry.latticeOp_projectedState GaugedU1.haar h
    (fun _ ↦ GaugedU1.continuous_chargeRep _) fun _ ↦ GaugedU1.continuous_chargeRep _).trans ?_
  rw [Finset.prod_const_one, Finset.prod_const_one, one_mul, one_smul]
  rfl

/-- **The final Statement of the source on the gauged state** with the matrix `T(t, y, z)`: it has
local gauge invariance, rotational invariance and charge conjugation symmetry. The parameters are
arbitrary; `t > 0` is not used. Source: arXiv:1507.08837, Statement of lines 1496–1500. -/
theorem gaugedState_translationForm (hL : 2 ∣ L) {ηp : ℂ} (hp : ηp ^ 4 = -1) (t y z : ℂ) :
    gaugedState hL (U1.translationForm ηp t y z) ∈
        (compactSystem (fun _ ↦ ℤˣ) (fun _ ↦ ℤˣ) (squareTorus L)
          (fun x ↦ GaugedU1.chargeRep fun _ : Unit ↦ -((stagger hL x : ℤˣ) : ℤ)) GaugedU1.haar
          (GaugedU1.continuous_chargeRep fun _ : Unit ↦ 1)).physical ∧
      latticeOp GaugedU1.haar (squareTorusRotation L) (ContinuousMulEquiv.refl Circle)
        (matterRotation L ηp) (gaugedState hL (U1.translationForm ηp t y z)) =
          gaugedState hL (U1.translationForm ηp t y z) ∧
      ∀ v, latticeOp GaugedU1.haar (squareTorusTranslation L v) (signAut (stagger hL v))
        (matterTranslation v) (gaugedState hL (U1.translationForm ηp t y z)) =
          gaugedState hL (U1.translationForm ηp t y z) := by
  refine ⟨(state (stagger hL) _).toLp_projectedState_mem_physical GaugedU1.haar _
    fun _ ↦ GaugedU1.continuous_chargeRep _, ?_,
    translation_gaugedState hL _⟩
  obtain ⟨t', x, y', z', w, h⟩ :=
    ((U1.rotForm_and_antisymm_iff hp _).mpr ⟨t, y, z, rfl⟩).1
  rw [h]
  exact rotation_gaugedState hL hp t' x y' z' w

end StaggeredU1

end FermionicPEPS

end LGT

end
