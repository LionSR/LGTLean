/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Z2Loops

/-!
# The sectors of the dual Gauss law

On a lattice with non-contractible cycles the configurations of the auxiliary field obeying the
dual Gauss law at the plaquettes are not all created from `|L = 0⟩` by the operators `A_x`. On
the torus, arXiv:1805.05347, line 446, adds the strings `A_hor`, `A_vert` of `X` along a
horizontal and a vertical line wrapping the torus: the space of loops splits into four sectors
`A_hor^{n_h} A_vert^{n_v} span{A_L |L = 0⟩}`. This file treats a sector of any lattice, given by a
configuration `c : E → ℤ₂` of the auxiliary field, the eigenvalues `Z_ℓ = c_ℓ`; on the torus `c`
is `A_hor^{n_h} A_vert^{n_v} |L = 0⟩`.

Conjugation by `X^{c_ℓ}` turns `Z_ℓ` into `c_ℓ Z_ℓ` and fixes `X_ℓ`. So the sector `c` is the
sector `L = 0` for the qubit embeddings `q^c_ℓ = q_ℓ ∘ Ad(X^{c_ℓ})`
(`LGT.GaugeSystem.twistQubit`): the `ℤ₂` gauge transformations, built from the `X_ℓ`, are the
same for `q` and `q^c` (`LGT.GaugeSystem.z2Gauge_twistQubit`), the projection onto `|c⟩` is the
projection onto `|L = 0⟩` for `q^c` (`LGT.GaugeSystem.zConfigProj`), and the string of `Z` along
a path `p` becomes `c(p) ∏_{ℓ ∈ p} Z_ℓ`, with `c(p) = ∏_{ℓ ∈ p} c_ℓ` the holonomy of `c`. All
statements of `LGTLean/Reduction/FermionElimination/Z2Equivalence.lean` and
`LGTLean/Reduction/FermionElimination/Z2Loops.lean` therefore hold in every sector, with the dual
Gauss law `(∏_{ℓ ∈ p} Z_ℓ) Ψ' = c(p) Ψ'` on every closed path `p`, and with the enlarged
Hamiltonian compressed to the Hamiltonian `H_c` whose Wilson loops and hopping terms along a path
`p` are multiplied by `c(p)` (`LGT.GaugeSystem.KogutSusskind.twist`): a `ℤ₂` flux `c(p)` through
the closed paths. When `c` has trivial holonomy around every plaquette, `H_c` differs from `H` by
the signs of the hopping terms across the line of `A_hor` or `A_vert`; this is the source's remark
that `H'` is equivalent to `H` only in the sector `n_h = n_v = 0` (line 446), here as the identity
of the Hamiltonian of each sector.

The dual Gauss law of a sector is imposed on a family of closed paths whose holonomies determine
those of all closed paths, such as the plaquettes and the two non-contractible cycles of the
torus; it then holds on every closed path (`LGT.GaugeSystem.tmul_zString_mul_of_generates`).

## Main definitions

* `LGT.GaugeSystem.twistQubit` — the qubit embeddings `q_ℓ ∘ Ad(X^{c_ℓ})`.
* `LGT.GaugeSystem.zConfigProj` — the projection onto the configuration `Z_ℓ = c_ℓ`.
* `LGT.GaugeSystem.KogutSusskind.twist` — the couplings with the flux `c(p)` along every path.

## Main results

* `LGT.GaugeSystem.isometry_z2Average_zConfigProj`,
  `LGT.GaugeSystem.isometry_z2Average_zConfigProj_singleton` — `W_c' W_c`.
* `LGT.GaugeSystem.z2Average_mul_tmul_zConfigProj_mul`,
  `LGT.GaugeSystem.z2Average_mul_tmul_zConfigProj_mul_singleton` — `W_c` maps onto the
  enlarged physical space of the sector `c`.
* `LGT.GaugeSystem.tmul_zString_mul_z2Average_mul_tmul_zConfigProj` — the range of `W_c` lies
  in the sector `c`.
* `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_zConfigProj`,
  `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_zConfigProj_singleton`
  — `W_c' H' W_c` is `H_c`.
* `LGT.GaugeSystem.tmul_zString_mul_of_generates` — the dual Gauss law on a generating family of
  closed paths gives it on every closed path.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace Z2Extension

/-- `X^s X^t X^{-s} = X^t`: the strings `A_hor`, `A_vert` of `X` commute with the operators
`A_x` (arXiv:1805.05347, lines 397 and 446). -/
theorem conjAlgEquiv_flip_flip (s t : ℤˣ) :
    conjAlgEquiv ℂ (flip s) (flip t : Qubit) = flip t := by
  rw [conjAlgEquiv_apply, (commute_flip s t).eq, mul_assoc, Units.mul_inv, mul_one]

/-- A sign squares to `1`: the strings of `Z` of arXiv:1805.05347, `Gauss3` (lines 399–403),
are involutions. -/
theorem unitSign_smul_unitSign_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (u : ℤˣ) (x : M) :
    unitSign u • unitSign u • x = x := by
  rw [smul_smul, unitSign_mul_self, one_smul]

/-- Multiplying by a sign is an involution: `LGT.unitSign u • x = y ↔ x = LGT.unitSign u • y`
(for the eigenvalues `±1` of `Gauss3`, arXiv:1805.05347, lines 399–403). -/
theorem eq_unitSign_smul_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (u : ℤˣ) (x y : M) :
    unitSign u • x = y ↔ x = unitSign u • y := by
  constructor
  · rintro rfl; rw [unitSign_smul_unitSign_smul]
  · rintro rfl; rw [unitSign_smul_unitSign_smul]

/-- A vector fixed up to two different signs vanishes: a state cannot have two eigenvalues of
the string of `Z` of a closed path (arXiv:1805.05347, lines 399–403 and 446). -/
theorem eq_zero_of_unitSign_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {u v : ℤˣ} (h : u ≠ v)
    {x : M} (hx : unitSign u • x = unitSign v • x) : x = 0 := by
  have huv : unitSign u = -unitSign v := by
    rw [← mul_one (unitSign u), ← unitSign_mul_self v, ← mul_assoc, ← unitSign_mul,
        units_int_mul_eq_neg_one h]
    simp [unitSign]
  rw [huv, neg_smul, eq_comm, ← sub_eq_zero, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
    smul_eq_zero] at hx
  rcases hx with hx | hx
  · rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num [unitSign] at hx
  · exact hx

end Z2Extension

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-! ### The twisted qubit embeddings -/

/-- **The qubit embeddings of the sector `c`**: `q^c_ℓ(a) = q_ℓ(X^{c_ℓ} a X^{c_ℓ})`. They send
`Z` to `c_ℓ Z_ℓ` and `X` to `X_ℓ`; conjugation by the string `∏_{c_ℓ = -1} X_ℓ`, the operator
`A_hor^{n_h} A_vert^{n_v}` of arXiv:1805.05347, line 446, on the torus. -/
def twistQubit (c : E → ℤˣ) (e : E) : Qubit →ₐ[ℂ] Q :=
  (q e).comp (conjAlgEquiv ℂ (flip (c e))).toAlgHom

/-- The embeddings of the sector `c` (arXiv:1805.05347, line 446). -/
theorem twistQubit_apply (c : E → ℤˣ) (e : E) (a : Qubit) :
    twistQubit q c e a = q e (conjAlgEquiv ℂ (flip (c e)) a) :=
  rfl

include hq in
/-- The embeddings of a sector commute on different links, like the qubits of the auxiliary
field (arXiv:1805.05347, line 380). -/
theorem twistQubit_commute (c : E → ℤˣ) :
    Pairwise fun e e' ↦ ∀ a b, Commute (twistQubit q c e a) (twistQubit q c e' b) :=
  fun _ _ h _ _ ↦ hq h _ _

/-- `q^c_ℓ(Z) = c_ℓ Z_ℓ`: the operator `A_hor` or `A_vert` of arXiv:1805.05347, line 446,
flips `Z_ℓ` on its links. -/
theorem twistQubit_pauliZ (c : E → ℤˣ) (e : E) :
    twistQubit q c e pauliZ = unitSign (c e) • q e pauliZ := by
  rw [twistQubit_apply, conjAlgEquiv_flip_pauliZ, map_smul]

/-- `q^c_ℓ(X^s) = X_ℓ^s`: the operators `X` of the Gauss law `Gauss2` (arXiv:1805.05347,
lines 389–398) are the same in every sector. -/
theorem twistQubit_flip (c : E → ℤˣ) (e : E) (s : ℤˣ) :
    twistQubit q c e (Z2Extension.flip s) = q e (Z2Extension.flip s) := by
  rw [twistQubit_apply, conjAlgEquiv_flip_flip]

/-- The string of `Z` for the embeddings of the sector `c` is `c(p) ∏_{ℓ ∈ p} Z_ℓ`
(arXiv:1805.05347, lines 399–403 and 446). -/
theorem zString_twistQubit (c : E → ℤˣ) :
    ∀ {x y : V} (p : Λ.Path x y), zString (twistQubit q c) p = unitSign (p.holonomy c) • zString q p
  | _, _, .nil v => by simp [Lattice.Path.holonomy, unitSign]
  | _, _, .forward e p => by
    rw [zString_forward, zString_forward, zString_twistQubit c p, twistQubit_pauliZ,
      smul_mul_smul_comm, Lattice.Path.holonomy, unitSign_mul]
  | _, _, .backward e p => by
    rw [zString_backward, zString_backward, zString_twistQubit c p, twistQubit_pauliZ,
      smul_mul_smul_comm, Lattice.Path.holonomy, unitSign_mul, unitSign_inv]

/-- The enlarged link embeddings for `q` and `q^c` agree on the gauge transformations of the
links, the translations `Θ_g ⊗ X^s` (arXiv:1805.05347, lines 389–398 and 446). -/
theorem z2Extension_twistQubit_linkEmb_leftRight (c : E → ℤˣ) (e : E) (x y : G × ℤˣ) :
    (GS.z2Extension hJW (twistQubit q c) (twistQubit_commute q hq c)).linkEmb e
        ((GS.link e).z2Extension.leftRight (x, y) : AL e ⊗[ℂ] Qubit) =
      (GS.z2Extension hJW q hq).linkEmb e
        ((GS.link e).z2Extension.leftRight (x, y) : AL e ⊗[ℂ] Qubit) := by
  rw [GaugeLink.leftRight_apply, Units.val_mul]
  change (GS.z2Extension hJW (twistQubit q c) _).linkEmb e
      ((AuxField.tensorUnits (GS.link e).left flip x : AL e ⊗[ℂ] Qubit) *
        AuxField.tensorUnits (GS.link e).right flip y) =
    (GS.z2Extension hJW q hq).linkEmb e
      ((AuxField.tensorUnits (GS.link e).left flip x : AL e ⊗[ℂ] Qubit) *
        AuxField.tensorUnits (GS.link e).right flip y)
  rw [AuxField.coe_tensorUnits, AuxField.coe_tensorUnits, Algebra.TensorProduct.tmul_mul_tmul,
    z2Extension_linkEmb_tmul, z2Extension_linkEmb_tmul]
  simp only [map_mul, twistQubit_flip]

variable [Fintype V] [Fintype E]

/-- **The gauge transformations do not see the twist**: the gauge transformations of the enlarged
system are the same for the qubit embeddings `q` and `q^c`, since they act on the qubits by the
`X_ℓ` (arXiv:1805.05347, lines 389–398 and 446). -/
theorem z2Extension_twistQubit_gauge (c : E → ℤˣ) (g : V → G × ℤˣ) :
    ((GS.z2Extension hJW (twistQubit q c) (twistQubit_commute q hq c)).gauge g : 𝒜 ⊗[ℂ] Q) =
      (GS.z2Extension hJW q hq).gauge g := by
  rw [coe_gauge, coe_gauge]
  congr 1
  simp only [gaugeLinks, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.noncommPiCoprod_apply]
  refine Finset.noncommProd_congr rfl (fun e _ ↦ ?_) _
  exact GS.z2Extension_twistQubit_linkEmb_leftRight hJW q hq c e _ _

/-- The `ℤ₂` gauge transformations `A_x e^{iπ n_x}` are the same in every sector
(arXiv:1805.05347, lines 389–398 and 446). -/
theorem z2Gauge_twistQubit (c : E → ℤˣ) (s : V → ℤˣ) :
    (GS.z2Gauge hJW (twistQubit q c) (twistQubit_commute q hq c) s : 𝒜 ⊗[ℂ] Q) =
      GS.z2Gauge hJW q hq s :=
  GS.z2Extension_twistQubit_gauge hJW q hq c _

/-- The sum of the `ℤ₂` gauge transformations is the same in every sector (arXiv:1805.05347,
lines 414–436 and 446). -/
theorem z2Average_twistQubit [DecidableEq V] (c : E → ℤˣ) (S : Finset V) :
    GS.z2Average hJW (twistQubit q c) (twistQubit_commute q hq c) S = GS.z2Average hJW q hq S :=
  Finset.sum_congr rfl fun s _ ↦ GS.z2Gauge_twistQubit hJW q hq c s

/-! ### The projection onto a configuration -/

/-- **The projection onto the configuration `c` of the auxiliary field**,
`|c⟩⟨c| = ∏_ℓ (1 + c_ℓ Z_ℓ)/2`: the projection onto `|L = 0⟩` for the embeddings of the sector
`c`. On the torus, for the configuration of `A_hor^{n_h} A_vert^{n_v} |L = 0⟩`, this is the
reference state of the sector `(n_h, n_v)` of arXiv:1805.05347, line 446. -/
def zConfigProj (c : E → ℤˣ) : Q :=
  zeroLoop (twistQubit q c) (twistQubit_commute q hq c)

/-- `Z_ℓ |c⟩⟨c| = c_ℓ |c⟩⟨c|` (arXiv:1805.05347, lines 414–418 and 446). -/
theorem pauliZ_mul_zConfigProj (c : E → ℤˣ) (e : E) :
    q e pauliZ * zConfigProj q hq c = unitSign (c e) • zConfigProj q hq c := by
  have h := pauliZ_mul_zeroLoop (twistQubit q c) (twistQubit_commute q hq c) e
  rw [twistQubit_pauliZ, smul_mul_assoc, eq_unitSign_smul_iff] at h
  exact h

/-- `|c⟩⟨c| Z_ℓ = c_ℓ |c⟩⟨c|` (arXiv:1805.05347, lines 414–418 and 446). -/
theorem zConfigProj_mul_pauliZ (c : E → ℤˣ) (e : E) :
    zConfigProj q hq c * q e pauliZ = unitSign (c e) • zConfigProj q hq c := by
  have h := zeroLoop_mul_pauliZ (twistQubit q c) (twistQubit_commute q hq c) e
  rw [twistQubit_pauliZ, mul_smul_comm, eq_unitSign_smul_iff] at h
  exact h

/-- `|c⟩⟨c|` is a projection (arXiv:1805.05347, lines 414–418 and 446). -/
theorem zConfigProj_mul_self (c : E → ℤˣ) :
    zConfigProj q hq c * zConfigProj q hq c = zConfigProj q hq c :=
  zeroLoop_mul_self (twistQubit q c) (twistQubit_commute q hq c)

/-- The sector of the configuration without loops is that of `|L = 0⟩` (arXiv:1805.05347,
lines 418 and 446). -/
theorem zConfigProj_one : zConfigProj q hq 1 = zeroLoop q hq := by
  have h : twistQubit q 1 = q := funext fun e ↦ AlgHom.ext fun a ↦ by
    rw [twistQubit_apply, Pi.one_apply, map_one, conjAlgEquiv_apply]
    simp
  unfold zConfigProj
  congr 1

omit [Fintype V] in
/-- `(∏_{ℓ ∈ p} Z_ℓ) |c⟩⟨c| = c(p) |c⟩⟨c|` (arXiv:1805.05347, lines 399–403 and 446). -/
theorem zString_mul_zConfigProj (c : E → ℤˣ) {x y : V} (p : Λ.Path x y) :
    zString q p * zConfigProj q hq c = unitSign (p.holonomy c) • zConfigProj q hq c := by
  have h := zString_mul_of_forall (twistQubit q c)
    (pauliZ_mul_zeroLoop (twistQubit q c) (twistQubit_commute q hq c)) p
  rw [zString_twistQubit, smul_mul_assoc, eq_unitSign_smul_iff] at h
  exact h

/-! ### The isometry and the range in a sector -/

section Average

variable [DecidableEq V]

/-- **`W_c` is an isometry on the even sector**: on a connected lattice without outside vertices,
`W_c' W_c = 2^{N_v} (1 + Γ) ⊗ |c⟩⟨c|` for `W_c = (Σ_s Θ_s)(1 ⊗ |c⟩⟨c|)`. Source:
arXiv:1805.05347, lines 433–443 and 446, in the sector `c`. -/
theorem isometry_z2Average_zConfigProj [Nonempty V] (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (c : E → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq c) * GS.z2Average hJW q hq ∅ * GS.z2Average hJW q hq ∅ *
        (1 ⊗ₜ zConfigProj q hq c) =
      (2 ^ Fintype.card V : ℂ) • ((1 + GS.jwStringOn τ Finset.univ) ⊗ₜ zConfigProj q hq c) := by
  rw [← GS.z2Average_twistQubit hJW q hq c]
  exact GS.isometry_z2Average hJW _ _ (zeroLoop_mul_pauliZ _ _) (pauliZ_mul_zeroLoop _ _)
    (zeroLoop_mul_self _ _) hconn

/-- **`W_c` is an isometry with an outside vertex**: `W_c' W_c = |fixingSet {o}| (1 ⊗ |c⟩⟨c|)`.
Source: arXiv:1805.05347, lines 433–443, with the dangling links of Fig. 3a, in the sector
`c`. -/
theorem isometry_z2Average_zConfigProj_singleton (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (o : V) (c : E → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq c) * GS.z2Average hJW q hq {o} * GS.z2Average hJW q hq {o} *
        (1 ⊗ₜ zConfigProj q hq c) =
      ((fixingSet {o}).card : ℂ) • ((1 : 𝒜) ⊗ₜ zConfigProj q hq c) := by
  rw [← GS.z2Average_twistQubit hJW q hq c]
  exact GS.isometry_z2Average_singleton hJW _ _ (zeroLoop_mul_pauliZ _ _)
    (pauliZ_mul_zeroLoop _ _) (zeroLoop_mul_self _ _) hconn o

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The dual Gauss law of the sector `c` for `q` is the dual Gauss law of `L = 0` for `q^c`
(arXiv:1805.05347, lines 399–403 and 446). -/
theorem tmul_zString_twistQubit_mul (c : E → ℤˣ) {x : V} (p : Λ.Path x x) {Ψ : 𝒜 ⊗[ℂ] Q}
    (h : (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy c) • Ψ) :
    (1 ⊗ₜ zString (twistQubit q c) p) * Ψ = Ψ := by
  rw [zString_twistQubit, TensorProduct.tmul_smul, smul_mul_assoc, h, unitSign_smul_unitSign_smul]

/-- **`W_c` maps onto the enlarged physical space of the sector `c`**: on a connected lattice,
every `Ψ'` obeying the `ℤ₂` Gauss laws and the dual Gauss law `(∏_{ℓ ∈ p} Z_ℓ) Ψ' = c(p) Ψ'` of
the sector on every closed path satisfies `(Σ_s Θ_s)(1 ⊗ |c⟩⟨c|) Ψ' = 2 Ψ'`. Source:
arXiv:1805.05347, lines 414–436 and 446. -/
theorem z2Average_mul_tmul_zConfigProj_mul [Nonempty V] (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (c : E → ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q} (hG : ∀ s, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hZ : ∀ (x : V) (p : Λ.Path x x), (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy c) • Ψ) :
    GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq c) * Ψ = (2 : ℂ) • Ψ := by
  rw [← GS.z2Average_twistQubit hJW q hq c]
  exact GS.z2Average_mul_tmul_zeroLoop_mul hJW _ _ hconn
    (fun s ↦ by rw [z2Gauge_twistQubit]; exact hG s)
    fun x p ↦ tmul_zString_twistQubit_mul q c p (hZ x p)

/-- **`W_c` maps onto the enlarged physical space of the sector `c` with an outside vertex**:
`(Σ_s Θ_s)(1 ⊗ |c⟩⟨c|) Ψ' = Ψ'`. Source: arXiv:1805.05347, lines 414–436, with the dangling
links of Fig. 3a. -/
theorem z2Average_mul_tmul_zConfigProj_mul_singleton (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (o : V) (c : E → ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s ∈ fixingSet {o}, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hZ : ∀ (x : V) (p : Λ.Path x x), (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy c) • Ψ) :
    GS.z2Average hJW q hq {o} * (1 ⊗ₜ zConfigProj q hq c) * Ψ = Ψ := by
  rw [← GS.z2Average_twistQubit hJW q hq c]
  exact GS.z2Average_mul_tmul_zeroLoop_mul_singleton hJW _ _ hconn o
    (fun s hs ↦ by rw [z2Gauge_twistQubit]; exact hG s hs)
    fun x p ↦ tmul_zString_twistQubit_mul q c p (hZ x p)

omit [Fintype V] [DecidableEq V] in
/-- **The range of `W_c` lies in the sector `c`**: `(∏_{ℓ ∈ p} Z_ℓ) W_c = c(p) W_c` for every
closed path `p`. Source: arXiv:1805.05347, lines 399–403 and 446. -/
theorem tmul_zString_mul_z2Average_mul_tmul_zConfigProj [Fintype V] [DecidableEq V]
    (S : Finset V) (c : E → ℤˣ) {x : V} (p : Λ.Path x x) :
    (1 ⊗ₜ zString q p) * (GS.z2Average hJW q hq S * (1 ⊗ₜ zConfigProj q hq c)) =
      unitSign (p.holonomy c) • (GS.z2Average hJW q hq S * (1 ⊗ₜ zConfigProj q hq c)) := by
  rw [← mul_assoc, ← (GS.commute_z2Average_tmul_zString hJW q hq S p).eq, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, zString_mul_zConfigProj,
    TensorProduct.tmul_smul, mul_smul_comm]

end Average

/-! ### Generating families of closed paths -/

omit [Fintype V] in
/-- A string of `Z` acts on the joint eigenspace `z` of the `Z_ℓ` by the holonomy of `z`
(arXiv:1805.05347, lines 399–403 and 414–418). -/
theorem zOf_prod_mul_jointProj (z : E → ℤˣ) :
    letI := zAlgebraCommRing q hq
    ∀ {x y : V} (p : Λ.Path x y),
      (p.linkList.map (zOf q)).prod * jointProj (zOf q) z =
        unitSign (p.holonomy z) • jointProj (zOf q) z := by
  let _ := zAlgebraCommRing q hq
  intro x y p
  induction p with
  | nil v => simp [Lattice.Path.holonomy, unitSign]
  | forward e p ih =>
    rw [Lattice.Path.linkList_forward, List.map_cons, List.prod_cons, mul_assoc, ih,
      mul_smul_comm, mul_jointProj (zOf_mul_self q), smul_smul, Lattice.Path.holonomy, unitSign_mul,
      mul_comm]
  | backward e p ih =>
    rw [Lattice.Path.linkList_backward, List.map_cons, List.prod_cons, mul_assoc, ih,
      mul_smul_comm, mul_jointProj (zOf_mul_self q), smul_smul, Lattice.Path.holonomy, unitSign_mul,
      unitSign_inv, mul_comm]

omit [Fintype V] [Fintype E] in
include hq in
/-- **The dual Gauss law on a generating family of closed paths.** If the holonomies of a
configuration around the closed paths `loops i` determine its holonomy around every closed path,
then a state obeying the dual Gauss law `(∏_{ℓ ∈ p} Z_ℓ) Ψ = c(p) Ψ` of the sector `c` on the
paths `loops i` obeys it on every closed path. On the open lattice of the source the plaquettes
form such a family (lines 399–403); on the torus the plaquettes and the two non-contractible
cycles (line 446). The proof decomposes `Ψ` over the joint eigenspaces of the `Z_ℓ`: on each
nonzero component the eigenvalues form a configuration with the holonomies of `c` around the
`loops i`, hence around every closed path. -/
theorem tmul_zString_mul_of_generates [Finite E] {ι : Type*} (loops : ι → Σ x : V, Λ.Path x x)
    (c : E → ℤˣ)
    (hgen : ∀ z : E → ℤˣ, (∀ i, (loops i).2.holonomy z = (loops i).2.holonomy c) →
      ∀ (x : V) (p : Λ.Path x x), p.holonomy z = p.holonomy c)
    {Ψ : 𝒜 ⊗[ℂ] Q}
    (hΨ : ∀ i, (1 ⊗ₜ zString q (loops i).2) * Ψ = unitSign ((loops i).2.holonomy c) • Ψ)
    {x : V} (p : Λ.Path x x) :
    (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy c) • Ψ := by
  let _ := zAlgebraCommRing q hq
  have := Fintype.ofFinite E
  classical
  have hz : ∀ {y w : V} (r : Λ.Path y w), (1 : 𝒜) ⊗ₜ zString q r =
      zIncl q 𝒜 ((r.linkList.map (zOf q)).prod) := fun r ↦ by
    rw [zIncl_apply, ← zString_eq_prod]
  -- The component of `Ψ` in the joint eigenspace `z`.
  have hcomp : ∀ z : E → ℤˣ, ∀ {y : V} (r : Λ.Path y y),
      (1 ⊗ₜ zString q r) * (zIncl q 𝒜 (jointProj (zOf q) z) * Ψ) =
        unitSign (r.holonomy z) • (zIncl q 𝒜 (jointProj (zOf q) z) * Ψ) := by
    intro z y r
    rw [hz, ← mul_assoc, ← map_mul, zOf_prod_mul_jointProj, map_smul, smul_mul_assoc]
  have hterm : ∀ z : E → ℤˣ,
      unitSign (p.holonomy z) • (zIncl q 𝒜 (jointProj (zOf q) z) * Ψ) =
        unitSign (p.holonomy c) • (zIncl q 𝒜 (jointProj (zOf q) z) * Ψ) := fun z ↦ by
    by_cases hc : ∀ i, (loops i).2.holonomy z = (loops i).2.holonomy c
    · rw [hgen z hc x p]
    · obtain ⟨i, hi⟩ := not_forall.1 hc
      have h0 : zIncl q 𝒜 (jointProj (zOf q) z) * Ψ = 0 := by
        refine eq_zero_of_unitSign_smul_eq hi ?_
        rw [← hcomp z (loops i).2, hz, ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc,
          ← hz, hΨ, mul_smul_comm]
      rw [h0, smul_zero, smul_zero]
  have hsum : Ψ = ∑ z, zIncl q 𝒜 (jointProj (zOf q) z) * Ψ := by
    rw [← Finset.sum_mul, ← map_sum, sum_jointProj, map_one, one_mul]
  rw [hsum, Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ (hcomp z p).trans (hterm z)

/-! ### The Hamiltonian of a sector -/

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H)

/-- **The couplings with a `ℤ₂` flux**: the Wilson loop and the hopping term along a path `p`
multiplied by the holonomy `c(p) = ∏_{ℓ ∈ p} c_ℓ`, the electric and mass terms unchanged. It is
the Hamiltonian to which `H'` is equivalent in the sector `c` of the auxiliary field
(arXiv:1805.05347, line 446). -/
def twist (c : E → ℤˣ) : GS.KogutSusskind P H where
  electric := K.electric
  electric_mem := K.electric_mem
  mass := K.mass
  mass_mem := K.mass_mem
  plaquette := K.plaquette
  plaquetteCoupling p := unitSign ((K.plaquette p).2.holonomy c) * K.plaquetteCoupling p
  hop := K.hop
  hopCoupling h := unitSign ((K.hop h).2.2.holonomy c) * K.hopCoupling h

omit [Fintype V] [Fintype E] in
/-- The twist by a configuration with trivial holonomy around every plaquette of the Hamiltonian
changes only the hopping terms (arXiv:1805.05347, line 446). -/
theorem twist_plaquetteCoupling (c : E → ℤˣ) {p : P}
    (hp : (K.plaquette p).2.holonomy c = 1) :
    (K.twist c).plaquetteCoupling p = K.plaquetteCoupling p := by
  simp [twist, hp, unitSign]

variable [LinearOrder V] [Fintype P] [Fintype H] (hmass : ∀ v, Commute (τ v) (K.mass v))

/-- **The enlarged Hamiltonian in the twisted embeddings**: `H'` for `q` is the enlarged
Hamiltonian of `H_c` for `q^c`, since `c(p)² = 1` (arXiv:1805.05347, lines 380–388 and
446). -/
theorem twist_z2Extension_twistQubit_fermionicHamiltonian (c : E → ℤˣ) :
    ((K.twist c).z2Extension hJW (twistQubit q c) (twistQubit_commute q hq c)
        hmass).fermionicHamiltonian τ =
      (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ := by
  rw [(K.twist c).z2Extension_fermionicHamiltonian hJW _ _ hmass,
    K.z2Extension_fermionicHamiltonian hJW q hq hmass]
  simp only [twist, zString_twistQubit, TensorProduct.tmul_smul, smul_smul]
  congr 3 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [mul_right_comm, unitSign_mul_self, one_mul]

include hmass in
/-- **`H' (1 ⊗ |c⟩⟨c|) = H_c ⊗ |c⟩⟨c|`**: on the configuration `c` of the auxiliary field the
enlarged Hamiltonian is the Hamiltonian with the flux `c`. Source: arXiv:1805.05347, lines
437–446. -/
theorem z2Extension_fermionicHamiltonian_mul_tmul_zConfigProj (c : E → ℤˣ) :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ * (1 ⊗ₜ zConfigProj q hq c) =
      (K.twist c).fermionicHamiltonian τ ⊗ₜ zConfigProj q hq c := by
  rw [← K.twist_z2Extension_twistQubit_fermionicHamiltonian hJW q hq hmass c]
  exact (K.twist c).z2Extension_fermionicHamiltonian_mul_tmul hJW _ _ hmass
    (pauliZ_mul_zeroLoop _ _)

variable [DecidableEq V]

include hmass in
/-- **`W_c' H' W_c = 2^{N_v} ((1 + Γ) H_c) ⊗ |c⟩⟨c|`** on a connected lattice without outside
vertices: in the sector `c` the enlarged Hamiltonian is equivalent to the Hamiltonian `H_c`
with the `ℤ₂` flux `c(p)` along every path, on the even states. Source: arXiv:1805.05347, lines
437–446. -/
theorem compress_z2Extension_fermionicHamiltonian_zConfigProj [Nonempty V]
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (c : E → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq c) * GS.z2Average hJW q hq ∅ *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq c)) =
      (2 ^ Fintype.card V : ℂ) •
        (((1 + GS.jwStringOn τ Finset.univ) * (K.twist c).fermionicHamiltonian τ) ⊗ₜ
          zConfigProj q hq c) := by
  rw [← K.twist_z2Extension_twistQubit_fermionicHamiltonian hJW q hq hmass c,
    ← GS.z2Average_twistQubit hJW q hq c]
  exact (K.twist c).compress_z2Extension_fermionicHamiltonian hJW _ _
    (zeroLoop_mul_pauliZ _ _) (pauliZ_mul_zeroLoop _ _) (zeroLoop_mul_self _ _) hmass hconn

include hmass in
/-- **`W_c' H' W_c = |fixingSet {o}| H_c ⊗ |c⟩⟨c|`** with an outside vertex `o`. Source:
arXiv:1805.05347, lines 437–446, with the dangling links of Fig. 3a. -/
theorem compress_z2Extension_fermionicHamiltonian_zConfigProj_singleton
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) (c : E → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq c) * GS.z2Average hJW q hq {o} *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq {o} * (1 ⊗ₜ zConfigProj q hq c)) =
      ((fixingSet {o}).card : ℂ) • ((K.twist c).fermionicHamiltonian τ ⊗ₜ zConfigProj q hq c) := by
  rw [← K.twist_z2Extension_twistQubit_fermionicHamiltonian hJW q hq hmass c,
    ← GS.z2Average_twistQubit hJW q hq c]
  exact (K.twist c).compress_z2Extension_fermionicHamiltonian_singleton hJW _ _
    (zeroLoop_mul_pauliZ _ _) (pauliZ_mul_zeroLoop _ _) (zeroLoop_mul_self _ _) hmass hconn o

end KogutSusskind

end GaugeSystem

end LGT
