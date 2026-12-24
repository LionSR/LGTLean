/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RepBasisLattice.FluxTubeMinimal
import LGTLean.Models.SU2Lattice.FluxTubeNonzero
import LGTLean.Realization.SU2Wigner

/-!
# The strong-coupling flux tube minimizes the electric energy between two charges

In the strong-coupling limit the Kogut–Susskind Hamiltonian reduces to its electric part
`H_E = Σ_e f(J_e)`, a function of the representation on every link of the representation basis
`⊕_J V_J ⊗ V_J^*`. With a static charge in the fundamental representation at `x` and the
opposite charge at `y`, the source asserts that "the minimal energy is obtained for the direct
line": every eigenvalue of `H_E` in this sector is at least `(g²/2) C₂(r) dist(x, y)`, attained by
the flux tube along a shortest path (arXiv:1503.02312v2, lines 1131–1157).
`LGTLean/Models/RepBasisLattice/FluxTubeMinimal.lean` proves the bound on any finite lattice, for
any group and any charge on which a central element acts nontrivially; this file applies it to
untruncated `SU(2)` with fermionic matter and shows that the string attains it.

For `SU(2)` with `z = -1`, `f(k) = (g²/2) (k/2)(k/2 + 1)` and `c = (g²/2) · 3/4`; the matter at a
vertex carries the charge of `z` through the parity `(-1)^{n_v}` (`secondQ (-1)` is the parity),
so the sector of the two charges is that of the states with odd fermion number at `x` and even
fermion number at every vertex other than `x` and `y`. The string `ψ†_x W(p) ψ_y |Ω_φ⟩` along a
path of length `φ(y) - φ(x)` lies in this sector and attains the bound
(`LGT.SU2Lattice.Untruncated.fermionHopping_vacuum_charges`).

**Corrected (false-source, flux-tube minimality):** line 1136 of the source, read for a general
representation `r`, is refuted by the `S₃` counterexample and by adjoint charges of `SU(2)`
(`LGTLean/Examples/SU2AdjointScreening.lean`); the permanent corrected statement assumes a central
element acting nontrivially on the charge. See
`docs/paper-gaps/zcr16_flux_tube_minimality.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1157, in particular line 1136
("The minimal energy is obtained for the direct line") and lines 1150–1157
(`E₀ = (g²/2) C₂(r) R`). The source asserts the minimality; the argument by the centre and cuts is
ours.

**Scope restriction (normalization and basis):** the `SU(2)` statements use the link variable of
`LGT.SU2Irreps.normCoupling`, as in `FluxTube.lean`; the minimality only uses the
representations on the blocks and is insensitive to the coupling. See
`docs/paper-gaps/su2_monomial_coupling.tex`.

## Main results

* `LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le` — for untruncated `SU(2)` with
  fermions: at least `(g²/2) · (3/4) · (φ(y) - φ(x))`.
* `LGT.SU2Lattice.Untruncated.fermionHopping_vacuum_charges`,
  `LGT.SU2Lattice.Untruncated.hasEigenvector_electric_fermionHopping_vacuum` — the string lies
  in the sector and is an eigenvector with eigenvalue `(g²/2) · (3/4) · |p|`, so a path of length
  `φ(y) - φ(x)` attains the bound.
-/

open scoped Matrix TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-- The second quantization of the central element `-1` is the fermion parity `(-1)^{n_v}`: the
matter at a vertex carries the charge of the centre through its parity. -/
theorem secondQ_neg_one : SU2Fermion.secondQ (-1) = SU2Fermion.parity := by
  refine LinearMap.ext fun p ↦ ?_
  simp [SU2Fermion.secondQ_apply, Matrix.det_neg, Matrix.neg_mulVec]

/-- The electric energy `(g²/2) j (j + 1)` of a real coupling is real. -/
theorem casimir_ofReal (g2 : ℝ) :
    casimir (g2 : ℂ) = fun k : ℕ ↦ ((g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)) : ℝ) : ℂ) := by
  funext k
  simp [casimir]

/-- **The flux tube minimizes the electric energy of untruncated `SU(2)` between two charges.**
Let `G` contain an element `z` with `D z = -1`, as `SU(2)` does. Let `Ψ` be a gauge-invariant
eigenvector of `H_E = (g²/2) Σ_e J_e (J_e + 1)` with odd fermion number at `x`, even fermion
number at every vertex other than `x` and `y`, and `g² ≥ 0`: the sector of a fundamental charge
at `x` and its partner at `y`. Then its eigenvalue is real and at least
`(g²/2) · (3/4) · (φ(y) - φ(x))` for every potential `φ` of slope at most one, in particular at
least `(g²/2) C₂(½) dist(x, y)`. Source: arXiv:1503.02312v2, lines 1131–1157 (line 1136, "The
minimal energy is obtained for the direct line"). -/
theorem exists_eigenvalue_eq_and_le [Fintype V] [Fintype E] {z : G} (hz : D z = -1) {g2 : ℝ}
    (hg : 0 ≤ g2) {x y : V} (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    {Ψ : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hΨ : ∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
      Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)) Ψ = Ψ)
    (hx : (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity Ψ = -Ψ)
    (hv : ∀ v, v ≠ x → v ≠ y →
      (RepBasis.system D (normCoupling D hD) Λ).matterEmb v SU2Fermion.parity Ψ = Ψ)
    {a : ℂ} (ha : Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
      (fun _ ↦ LGT.RepBasis.electric (casimir g2))) a Ψ) :
    ∃ t : ℝ, a = t ∧ g2 / 2 * (3 / 4) * ((φ y - φ x : ℤ) : ℝ) ≤ t := by
  rw [casimir_ofReal] at ha
  have hpar : ((SU2Fermion.matter D).charge z : Module.End ℂ SU2Fermion.Site) =
      SU2Fermion.parity := by
    change SU2Fermion.secondQ (D z) = _
    rw [hz, secondQ_neg_one]
  refine LGT.RepBasis.exists_eigenvalue_eq_and_le Λ (normCoupling D hD)
    (fun _ ↦ SU2Fermion.matter D) (z := z) (χ := fun k ↦ (-1 : ℂ) ^ k)
    (f := fun k : ℕ ↦ g2 / 2 * ((k : ℝ) / 2 * ((k : ℝ) / 2 + 1)))
    (fun k ↦ by rw [irrep_apply, hz, rep_neg_one]) (by positivity) (fun k ↦ by positivity)
    (fun k hk ↦ ?_) (ω := -1) (by norm_num) φ hφ hΨ (by rw [hpar, neg_one_smul]; exact hx)
    (fun v hvx hvy ↦ by rw [hpar]; exact hv v hvx hvy) ha
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h] at hk
    · exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable [Fintype V] [Fintype E]

include hD in
/-- An even matter state is invariant under every gauge transformation of determinant one. -/
theorem secondQ_of_parity {p : SU2Fermion.Site} (hp : SU2Fermion.parity p = p) (g : G) :
    SU2Fermion.secondQ (D g) p = p := by
  have h2 : p.2.1 = 0 := by
    have h := congrArg (fun q : SU2Fermion.Site ↦ q.2.1) hp
    simp only [SU2Fermion.parity_apply] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]
    linear_combination (-1 / 2 : ℂ) * hi
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [h2]
  · simp [hD]

variable [LinearOrder V]

/-- **The string is gauge invariant** when the matter state is even at every vertex. -/
theorem gauge_fermionHopping_vacuum {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (g : V → G) {x y : V} (p : Λ.Path x y) :
    ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  set S := RepBasis.system D (normCoupling D hD) Λ
  set u := S.gauge g
  have h := S.conj_gauge_fermionHopping (τ := τ) (fun _ ↦ SU2Fermion.parity_mem_invariants D) g p
  rw [conjAlgEquiv_apply] at h
  calc (u : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        (S.fermionHopping τ p (vacuum φ))
      = (↑u * S.fermionHopping τ p * ↑u⁻¹ * ↑u) (vacuum φ) := by
        rw [Units.inv_mul_cancel_right, Module.End.mul_apply]
    _ = S.fermionHopping τ p (vacuum φ) := by
        rw [h, Module.End.mul_apply,
          gauge_vacuum D hD Λ (fun v g ↦ secondQ_of_parity D hD (hpar v) g) g]

omit [Fintype E] in
/-- **The parity of the string at a vertex**: for an even matter state, the fermion parity at `w`
multiplies `ψ†_x W(p) ψ_y |Ω_φ⟩` by `-1` once for each of `x`, `y` equal to `w`. -/
theorem matterEmb_parity_fermionHopping_vacuum {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (w : V) {x y : V} (p : Λ.Path x y) :
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb w SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      ((if x = w then -1 else 1) * (if y = w then -1 else 1) : ℂ) •
        (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  set S := RepBasis.system D (normCoupling D hD) Λ
  set u : V → Module.End ℂ SU2Fermion.Site := fun v ↦ if v = w then SU2Fermion.parity else 1
  set ζ : V → ℂ := fun v ↦ if v = w then -1 else 1
  have hphase : ∀ v (A : Module.End ℂ SU2Fermion.Site),
      SU2Fermion.parity * A = -(A * SU2Fermion.parity) → IsPhased (u v) (ζ v) A := by
    intro v A hA
    by_cases hv : v = w
    · simp [IsPhased, u, ζ, hv, hA]
    · simp [IsPhased, u, ζ, hv]
  have h := S.isPhased_jwStringOn_fermionHopping τ u ζ ζ
    (fun v ↦ by by_cases hv : v = w <;> simp [u, hv])
    (fun v a ↦ hphase v _ (SU2Fermion.parity_anticomm_cdag a))
    (fun v a ↦ hphase v _ (SU2Fermion.parity_anticomm_c a)) p
  have hΓ : S.jwStringOn u Finset.univ = S.matterEmb w SU2Fermion.parity := by
    have h1 : S.jwStringOn u (Finset.univ.erase w) = 1 := by
      unfold GaugeSystem.jwStringOn
      refine (Finset.noncommProd_eq_pow_card _ _ _ 1 fun v hv ↦ ?_).trans (one_pow _)
      simp only [u, Finset.ne_of_mem_erase hv, ↓reduceIte, map_one]
    rw [S.jwStringOn_univ_eq (τ := u) w, h1, mul_one]
    simp [u]
  have hvac : S.matterEmb w SU2Fermion.parity (vacuum φ) = vacuum φ := by
    have := GaugeSystem.tensor_matterEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) w SU2Fermion.parity φ (fun _ : E ↦ linkVacuum) (c := 1)
      (by rw [hpar, one_smul])
    rwa [one_smul] at this
  rw [← Module.End.mul_apply, ← hΓ, h, LinearMap.smul_apply, Module.End.mul_apply, hΓ, hvac]

/-- **The string attains the bound.** For `x ≠ y` and a matter state even at every vertex, the
string `ψ†_x W(p) ψ_y |Ω_φ⟩` is gauge invariant, odd at `x` and `y`, and even elsewhere: it lies
in the sector of `LGT.SU2Lattice.Untruncated.exists_eigenvalue_eq_and_le`. When it is a
nonzero eigenvector of `H_E` (for a path followed forwards, with `φ` empty at `x` and doubly
occupied at `y`, `hasEigenvector_strongCoupling_fermionHopping_vacuum` with `m = 0`), its
eigenvalue `(g²/2) · (3/4) · |p|` equals the bound for a path of length `φ(y) - φ(x)`. Source:
arXiv:1503.02312v2, footnote lines 1141–1145 and lines 1150–1157. -/
theorem fermionHopping_vacuum_charges {φ : V → SU2Fermion.Site}
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    (∀ g, ((RepBasis.system D (normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) ∧
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb x SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      -(RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) ∧
    (RepBasis.system D (normCoupling D hD) Λ).matterEmb y SU2Fermion.parity
        ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) =
      -(RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) ∧
    ∀ v, v ≠ x → v ≠ y → (RepBasis.system D (normCoupling D hD) Λ).matterEmb v
        SU2Fermion.parity ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p
          (vacuum φ)) =
      (RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ) := by
  refine ⟨fun g ↦ gauge_fermionHopping_vacuum D hD Λ hpar g p, ?_, ?_, fun v hvx hvy ↦ ?_⟩
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [Ne.symm hxy]
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [hxy]
  · rw [matterEmb_parity_fermionHopping_vacuum D hD Λ hpar]
    simp [Ne.symm hvx, Ne.symm hvy]

/-- **The string is an eigenvector of `H_E` with the minimal energy.** For a path from `x ≠ y`
followed forwards along distinct links and a nonzero even matter state, empty at `x` and doubly
occupied at `y`, which is an eigenvector of the fermion number at every vertex, the string
`ψ†_x W(p) ψ_y |Ω_φ⟩` is a nonzero eigenvector of `H_E` with eigenvalue `(g²/2) · (3/4) · |p|`.
It lies in the sector of two charges (`fermionHopping_vacuum_charges`), so for a path of length
`φ(y) - φ(x)` it attains the bound of `exists_eigenvalue_eq_and_le`. Source:
arXiv:1503.02312v2, lines 1131–1157. -/
theorem hasEigenvector_electric_fermionHopping_vacuum (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.IsForwardSimple) (hxy : x ≠ y) {φ : V → SU2Fermion.Site} {k : V → ℂ}
    (hk : ∀ v, siteNumber (φ v) = k v • φ v) (hφ : ∀ v, φ v ≠ 0)
    (hpar : ∀ v, SU2Fermion.parity (φ v) = φ v) (hx : (φ x).1 ≠ 0) (hy : (φ y).2.2 ≠ 0) :
    Module.End.HasEigenvector ((RepBasis.system D (normCoupling D hD) Λ).electric
        (fun _ ↦ LGT.RepBasis.electric (casimir g2))) (g2 / 2 * (3 / 4) * p.length)
      ((RepBasis.system D (normCoupling D hD) Λ).fermionHopping τ p (vacuum φ)) := by
  simpa using hasEigenvector_strongCoupling_fermionHopping_vacuum D hD Λ g2 0 p hp hxy hk hφ hpar
    hx hy

end Untruncated

end SU2Lattice

end LGT

end
