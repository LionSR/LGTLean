/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Reduction.Digital.Stator

/-!
# The digital plaquette interaction through a group-element stator

The link space of a finite group `G` in the group-element basis is `G → 𝕜`, and a configuration
of the links of a lattice is a function `g : E → G`. A control, an ancilla with the same space
`G → 𝕜`, is coupled to the link `e` by the controlled left translation
`U_e = Σ_g |g⟩⟨g|_e ⊗ Θ̃†_g`, `Θ̃†_g |h⟩ = |g h⟩`. Following a path, with `U_e` on the links
followed forwards and `U_e†` on those followed backwards, and acting on the control in the
state `|e⟩` of the unit, produces the stator `|g⟩ ↦ |g⟩ ⊗ |hol(g)⟩` of the holonomy of the path
(`LGT.Digital.pathCtrl_eq`). Every diagonal operator `f` of the control is therefore an
`S`-eigenoperator, paired with the diagonal operator `f(hol)` of the links, and conjugating
`e^{c f}` on the control by the sequence acts on the links as `e^{c f(hol)}`, exactly.

For the plaquette `U₁ U₂ U₃† U₄†` and `f(h) = Tr D(h) + Tr D(h⁻¹)`, the trace of the control
link variable plus its Hermitian conjugate for a unitary representation `D`, this is the
magnetic plaquette term `Tr(U₁ U₂ U₃† U₄†) + h.c.` and its evolution: one digital step of the
magnetic Hamiltonian, without Trotter error.

The identities hold on the whole link space, so in particular on the gauge-invariant subspace;
the plaquette operators act on the links only, and the matter is not involved.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the
group-element basis and the link variable `Ujmndef` (lines 218–231), the group element stator
and its eigenoperator relations (lines 501–512), the controlled interactions `U_i` and the
plaquette stator `S_□ = U₁ U₂ U₃† U₄† |in⟩` with the eigenoperator relation `eigrelplaq`
(lines 514–531), and the plaquette step `U_p` (lines 536–551).

**Scope restriction (finite groups):** the source treats compact or finite groups, with the
group element stator `∫ dg |g⟩⟨g| ⊗ |g⟩`; here `G` is finite and the integral is a sum. For an
infinite compact group the initial state `|e⟩` of the control is not a vector of `L²(G)`, and the
step is outside the scope of the library.
**Local fix (operator order):** the sequence follows `S_□ = U₁ U₂ U₃† U₄† |in⟩` (line 524);
the operator `𝒰_pe = 𝒰†_{4e} 𝒰†_{3e} 𝒰_{2e} 𝒰_{1e}` of `Upedef` (lines 583–585) applies the
interactions in the opposite order and, for a nonabelian group, produces the holonomy
`g₄⁻¹ g₃⁻¹ g₂ g₁` instead; and the final state of line 601 has `𝒰†_pe` twice where the second
is `𝒰_pe`. Both are documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.ctrlMul` — the controlled left translation `|x⟩|h⟩ ↦ |x⟩|c(x) h⟩`.
* `LGT.Digital.linkCtrl` — the interaction `U_e` of the control with the link `e`.
* `LGT.Digital.pathCtrl` — the sequence of interactions along a path.
* `LGT.Digital.magneticControl` — `Tr(Ũ + Ũ†)` on the control.

## Main results

* `LGT.Digital.isStatorEigenpair_ctrlMul` — the group element stator and its eigenoperators.
* `LGT.Digital.isStatorEigenpair_linkVariable` — `(U_{mn})_B S = S (U_{mn})_A`
  (arXiv:1607.08121, lines 506–512).
* `LGT.Digital.pathCtrl_eq` — the sequence along a path is controlled by the holonomy.
* `LGT.Digital.pathCtrl_squarePlaquette` — the plaquette sequence is `U₁ U₂ U₃† U₄†`.
* `LGT.Digital.isStatorEigenpair_magnetic` — the eigenoperator relation `eigrelplaq`.
* `LGT.Digital.pathCtrl_digital_evolution` — the digital step along a path is exact.
* `LGT.Digital.squarePlaquette_magnetic_evolution` — the plaquette step `U_p` evolves the links
  by the magnetic plaquette term (arXiv:1607.08121, lines 544–551).
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace Digital

variable {𝕜 G X : Type*} [Group G] [DecidableEq G] [DecidableEq X]

section CommRing

variable [CommRing 𝕜]

variable (𝕜) in
/-- **The controlled left translation** by `c : X → G`: `|x⟩|h⟩ ↦ |x⟩|c(x) h⟩` on the system
`X → 𝕜` and the control `G → 𝕜`. -/
def ctrlMul (c : X → G) : Matrix (X × G) (X × G) 𝕜 :=
  of fun p q ↦ if p.1 = q.1 ∧ p.2 = c q.1 * q.2 then 1 else 0

theorem ctrlMul_apply (c : X → G) (p q : X × G) :
    ctrlMul 𝕜 c p q = if p.1 = q.1 ∧ p.2 = c q.1 * q.2 then 1 else 0 :=
  rfl

theorem ctrlMul_one : ctrlMul 𝕜 (1 : X → G) = 1 := by
  ext ⟨x, h⟩ ⟨y, k⟩
  simp [ctrlMul_apply, one_apply, Prod.ext_iff]

variable [Fintype G] [Fintype X]

theorem ctrlMul_mul (c c' : X → G) : ctrlMul 𝕜 c * ctrlMul 𝕜 c' = ctrlMul 𝕜 (c * c') := by
  ext ⟨x, h⟩ ⟨y, k⟩
  simp only [mul_apply, ctrlMul_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Pi.mul_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz]) (by simp)]
    rw [Finset.sum_eq_single (c' x * k) (fun l _ hl ↦ by simp [hl]) (by simp)]
    simp [mul_assoc]
  · rw [Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_]
    · simp [hxy]
    · by_cases hz : x = z
      · subst hz
        simp [hxy]
      · simp [hz]

/-- The group element stator of `c` sends `|x⟩` to `|x⟩ ⊗ |c(x)⟩`: it is
`Σ_x |x⟩⟨x| ⊗ |c(x)⟩`. Source: arXiv:1607.08121, lines 501–505. -/
theorem stator_ctrlMul (c : X → G) :
    stator (ctrlMul 𝕜 c) (Pi.single (1 : G) (1 : 𝕜)) =
      of fun p x ↦ if p.1 = x ∧ p.2 = c x then 1 else 0 := by
  ext ⟨y, k⟩ x
  simp only [stator, mul_apply, ctrlMul_apply, attachKet_apply, Fintype.sum_prod_type, of_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz]) (by simp)]
  rw [Finset.sum_eq_single 1 (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp

/-- **The eigenoperators of a group element stator**: every diagonal operator `f` of the
control is paired with the diagonal operator `f ∘ c` of the system. Source: arXiv:1607.08121,
lines 501–512. -/
theorem isStatorEigenpair_ctrlMul (c : X → G) (f : G → 𝕜) :
    IsStatorEigenpair (stator (ctrlMul 𝕜 c) (Pi.single 1 1)) (diagonal fun x ↦ f (c x))
      (diagonal f) := by
  rw [IsStatorEigenpair, stator_ctrlMul]
  ext ⟨y, k⟩ x
  simp only [mul_apply, kroneckerMap_apply, one_apply, diagonal_apply, of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
  rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ne.symm hl]) (by simp)]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [hz]) (by simp)]
  by_cases h : y = x ∧ k = c x
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- **The group element stator of a link**, `S = Σ_g |g⟩⟨g| ⊗ |g⟩`, and its eigenoperator
relations `(U_{mn})_B S = S (U_{mn})_A` for the link variable `U_{mn} = Σ_g D(g)_{mn} |g⟩⟨g|` of
any representation `D`. The relation for `U†`, whose entries are `D(g⁻¹)_{mn}` for a unitary
`D`, is `LGT.Digital.isStatorEigenpair_ctrlMul` with `f g = D(g⁻¹)_{mn}`. Source:
arXiv:1607.08121, `Ujmndef` (lines 227–231) and lines 501–512. -/
theorem isStatorEigenpair_linkVariable {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n 𝕜) (m m' : n) :
    IsStatorEigenpair (stator (ctrlMul 𝕜 (id : G → G)) (Pi.single 1 1))
      (diagonal fun g ↦ D g m m') (diagonal fun g ↦ D g m m') :=
  isStatorEigenpair_ctrlMul id fun g ↦ D g m m'

/-! ### Paths -/

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}

variable (𝕜) in
/-- **The interaction of the control with the link `e`**, `U_e = Σ_g |g⟩⟨g|_e ⊗ Θ̃†_g` with
`Θ̃†_g |h⟩ = |g h⟩`. Source: arXiv:1607.08121, line 520. -/
def linkCtrl (e : E) : Matrix ((E → G) × G) ((E → G) × G) 𝕜 :=
  ctrlMul 𝕜 fun g ↦ g e

variable (𝕜) in
/-- **The sequence of interactions along a path**: `U_e` for a link followed forwards and
`U_e†` for a link followed backwards, the first link of the path leftmost. -/
def pathCtrl : ∀ {x y : V}, Λ.Path x y → Matrix ((E → G) × G) ((E → G) × G) 𝕜
  | _, _, .nil _ => 1
  | _, _, .forward e p => linkCtrl 𝕜 e * pathCtrl p
  | _, _, .backward e p => ctrlMul 𝕜 (fun g : E → G ↦ (g e)⁻¹) * pathCtrl p

/-- **The sequence along a path is controlled by the holonomy**: it sends `|g⟩|h⟩` to
`|g⟩|hol(g) h⟩`. -/
theorem pathCtrl_eq {x y : V} (p : Λ.Path x y) :
    pathCtrl 𝕜 p = ctrlMul 𝕜 (fun g : E → G ↦ p.holonomy g) := by
  induction p with
  | nil v => exact ctrlMul_one.symm
  | forward e p ih =>
    rw [pathCtrl, ih, linkCtrl, ctrlMul_mul]
    rfl
  | backward e p ih =>
    rw [pathCtrl, ih, ctrlMul_mul]
    rfl

/-- **The eigenoperator relation of a path stator**: the stator `S = U_path |e⟩` pairs every
diagonal operator `f` of the control with the diagonal operator `f(hol)` of the links. Source:
arXiv:1607.08121, `eigrelplaq`, lines 522–531. -/
theorem isStatorEigenpair_pathCtrl {x y : V} (p : Λ.Path x y) (f : G → 𝕜) :
    IsStatorEigenpair (stator (pathCtrl 𝕜 p) (Pi.single 1 1))
      (diagonal fun g : E → G ↦ f (p.holonomy g)) (diagonal f) := by
  rw [pathCtrl_eq]
  exact isStatorEigenpair_ctrlMul _ f

variable (𝕜) in
/-- **The magnetic operator of the control**, `Tr(Ũ + Ũ†)` with `Ũ_{mn} = Σ_h D(h)_{mn} |h⟩⟨h|`;
the Hermitian conjugate is written with `D(h⁻¹)`, which is `D(h)†` for a unitary `D`
(`LGT.Digital.trace_map_inv_of_mem_unitary`). Source: arXiv:1607.08121, lines 527–530 and 540. -/
def magneticControl {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n 𝕜) :
    Matrix G G 𝕜 :=
  diagonal fun h ↦ (D h).trace + (D h⁻¹).trace

/-- **The eigenoperator relation of the plaquette stator**,
`Tr(Ũ + Ũ†) S = S (Tr(U_path) + h.c.)`: the magnetic operator of the control is paired with the
Wilson loop of the path plus its conjugate. For the plaquette this is `eigrelplaq`
(arXiv:1607.08121, lines 527–531). -/
theorem isStatorEigenpair_magnetic {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n 𝕜) {x y : V} (p : Λ.Path x y) :
    IsStatorEigenpair (stator (pathCtrl 𝕜 p) (Pi.single 1 1))
      (diagonal fun g : E → G ↦ (D (p.holonomy g)).trace + (D (p.holonomy g)⁻¹).trace)
      (magneticControl 𝕜 D) :=
  isStatorEigenpair_pathCtrl p fun h ↦ (D h).trace + (D h⁻¹).trace

end CommRing

/-! ### Unitarity and the plaquette -/

section StarRing

variable [CommRing 𝕜] [StarRing 𝕜] [Fintype G] [Fintype X]

omit [Fintype G] [Fintype X] in
/-- The adjoint of a controlled left translation is the controlled translation by the
inverses. -/
theorem conjTranspose_ctrlMul (c : X → G) : (ctrlMul 𝕜 c)ᴴ = ctrlMul 𝕜 c⁻¹ := by
  ext ⟨x, h⟩ ⟨y, k⟩
  simp only [conjTranspose_apply, ctrlMul_apply, Pi.inv_apply, apply_ite star, star_one,
    star_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨rfl, rfl⟩
    simp
  · rintro ⟨rfl, rfl⟩
    simp

theorem conjTranspose_ctrlMul_mul_ctrlMul (c : X → G) : (ctrlMul 𝕜 c)ᴴ * ctrlMul 𝕜 c = 1 := by
  rw [conjTranspose_ctrlMul, ctrlMul_mul, inv_mul_cancel, ctrlMul_one]

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}

theorem conjTranspose_pathCtrl_mul_pathCtrl {x y : V} (p : Λ.Path x y) :
    (pathCtrl 𝕜 p : Matrix ((E → G) × G) ((E → G) × G) 𝕜)ᴴ * pathCtrl 𝕜 p = 1 := by
  rw [pathCtrl_eq]
  exact conjTranspose_ctrlMul_mul_ctrlMul _

/-- **The plaquette sequence is `U₁ U₂ U₃† U₄†`**, with the links `(x, 1)`, `(x + 1̂, 2)`,
`(x + 2̂, 1)`, `(x, 2)` of the plaquette at `x`. Source: arXiv:1607.08121, lines 514–524. -/
theorem pathCtrl_squarePlaquette {L : ℕ} [NeZero L] (v : ZMod L × ZMod L) :
    (pathCtrl 𝕜 (squarePlaquette v) :
        Matrix ((((ZMod L × ZMod L) × Bool) → G) × G) _ 𝕜) =
      linkCtrl 𝕜 (v, false) * linkCtrl 𝕜 ((v.1 + 1, v.2), true) *
        (linkCtrl 𝕜 ((v.1, v.2 + 1), false))ᴴ * (linkCtrl 𝕜 (v, true))ᴴ := by
  simp only [squarePlaquette, pathCtrl, linkCtrl, conjTranspose_ctrlMul, Matrix.mul_one,
    Matrix.mul_assoc]
  rfl

omit [DecidableEq G] [Fintype G] in
/-- For a unitary `D(h)`, the trace of `D(h⁻¹)` is the conjugate of the trace of `D(h)`: the
term `Tr D(h⁻¹)` of `LGT.Digital.magneticControl` is the Hermitian conjugate of `Tr D(h)`. -/
theorem trace_map_inv_of_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n 𝕜) {h : G} (hD : D h ∈ unitary (Matrix n n 𝕜)) :
    (D h⁻¹).trace = star (D h).trace := by
  have hinv : D h⁻¹ = star (D h) := by
    calc D h⁻¹ = D h⁻¹ * (D h * star (D h)) := by rw [Unitary.mul_star_self_of_mem hD, mul_one]
      _ = star (D h) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hinv, star_eq_conjTranspose, trace_conjTranspose]

end StarRing

/-! ### Exactness of the digital plaquette step -/

variable [Fintype G] {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}

open NormedSpace in
/-- **The digital step along a path is exact**: creating the path stator, evolving the control
by `e^{c f}` for a diagonal `f`, and undoing the stator evolves the links by `e^{c f(hol)}` and
returns the control to `|e⟩`. Source: arXiv:1607.08121, lines 544–551. -/
theorem pathCtrl_digital_evolution {x y : V} (p : Λ.Path x y) (f : G → ℂ) (c : ℂ) :
    (pathCtrl ℂ p)ᴴ * ((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ exp (c • diagonal f)) *
        pathCtrl ℂ p * attachKet (Pi.single (1 : G) (1 : ℂ)) =
      attachKet (Pi.single (1 : G) (1 : ℂ)) * exp (c • diagonal fun g : E → G ↦ f (p.holonomy g)) :=
  (isStatorEigenpair_pathCtrl p f).digital_evolution (conjTranspose_pathCtrl_mul_pathCtrl p) c

open NormedSpace in
/-- The exponential of a diagonal matrix is the diagonal of the exponentials. -/
theorem exp_smul_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (F : ι → ℂ) :
    exp (c • diagonal F) = diagonal fun i ↦ Complex.exp (c * F i) := by
  rw [← diagonal_smul, exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-- **The plaquette step `U_p` of the magnetic Hamiltonian is exact**: for the plaquette at `x`
and the control Hamiltonian `H̃_B = λ Tr(Ũ + Ũ†)`, the sequence
`U_p = U_□† e^{-i H̃_B τ} U_□` acts on `|ψ⟩ ⊗ |e⟩` as `e^{-i H_B(x) τ}` on the links, with
`H_B(x) = λ (Tr D(hol) + h.c.)` and `hol = g₁ g₂ g₃⁻¹ g₄⁻¹` (`LGT.holonomy_squarePlaquette`),
and returns the control to `|e⟩`. Both exponentials are diagonal in the group-element basis.
Source: arXiv:1607.08121, lines 536–551. -/
theorem squarePlaquette_magnetic_evolution {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n ℂ) {L : ℕ} [NeZero L] (v : ZMod L × ZMod L) (lam τ : ℂ) :
    (pathCtrl ℂ (squarePlaquette v))ᴴ *
        ((1 : Matrix ((ZMod L × ZMod L) × Bool → G) ((ZMod L × ZMod L) × Bool → G) ℂ) ⊗ₖ
          NormedSpace.exp ((-Complex.I * τ) • (lam • magneticControl ℂ D))) *
        pathCtrl ℂ (squarePlaquette v) * attachKet (Pi.single (1 : G) (1 : ℂ)) =
      attachKet (Pi.single (1 : G) (1 : ℂ)) * diagonal fun g ↦ Complex.exp (-Complex.I * τ *
        (lam * ((D ((squarePlaquette v).holonomy g)).trace +
          (D ((squarePlaquette v).holonomy g)⁻¹).trace))) := by
  have h := pathCtrl_digital_evolution (squarePlaquette v)
    (fun h ↦ lam * ((D h).trace + (D h⁻¹).trace)) (-Complex.I * τ)
  rw [exp_smul_diagonal (F := fun g : (ZMod L × ZMod L) × Bool → G ↦
    lam * ((D ((squarePlaquette v).holonomy g)).trace +
      (D ((squarePlaquette v).holonomy g)⁻¹).trace))] at h
  have hc : lam • magneticControl ℂ D =
      diagonal fun h ↦ lam * ((D h).trace + (D h⁻¹).trace) := by
    rw [magneticControl, ← diagonal_smul]
    rfl
  rw [hc]
  exact h

end Digital

end LGT
