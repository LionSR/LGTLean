/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import LGTLean.Gauge.SignDressing

/-!
# The flux of a sign variable, and its dressing by the strings of the fermions

Let a gauge system have on every link an operator `Z_e` that the gauge transformations multiply by a
sign `χ(g)` (`LGT.GaugeSystem.IsSignVariable`), such as the operator `Z` of the qubits of the
auxiliary `ℤ₂` gauge field of `LGTLean/Gauge/Z2Extension.lean`. The **flux** through a closed path
is `Z(p) = ∏_{e ∈ p} Z_e` (`LGT.GaugeSystem.signFlux`). It is the Wilson loop of a gauge system
with the same links, the link variables `Z_e` and the same charges
(`LGT.GaugeSystem.signSystem`), so that

* the flux is gauge invariant (`LGT.GaugeSystem.conj_gauge_signFlux`);
* **if an element `z` with `χ(z) = -1` acts as the parity of the fermions, the sign `W` that absorbs
  the Jordan–Wigner strings maps the flux to itself times parities of links that touch the path**,
  up to a sign: `W Z(p) W = ± Z(p) P(p)` (`LGT.GaugeSystem.exists_interlacingSign_mul_signFlux`).

So the condition that the flux is one is, after the strings are removed, still a condition on a
product of operators of single links near the path.
-/

open Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜)

/-- **A sign variable of the links**: operators `Z_e` that the translations by `g` on both sides
multiply by `χ(g)`, for a character `χ` with `χ(g⁻¹) = χ(g)`. -/
structure IsSignVariable (χ : G →* Matrix Unit Unit 𝕜) (Z : ∀ e, AL e) : Prop where
  /-- The character is a sign. -/
  inv_eq : ∀ g, χ g⁻¹ = χ g
  /-- The left translations. -/
  left : ∀ e g, conjAlgEquiv 𝕜 ((S.link e).left g) (Z e) = χ g () () • Z e
  /-- The right translations. -/
  right : ∀ e g, conjAlgEquiv 𝕜 ((S.link e).right g) (Z e) = χ g () () • Z e

variable {S} {χ : G →* Matrix Unit Unit 𝕜} {Z : ∀ e, AL e} (h : S.IsSignVariable χ Z)

/-- **The gauge system with the sign variables as link variables**, with the same translations of
the links and charges of the matter, and no matter multiplets. -/
def signSystem : GaugeSystem Λ χ AL AM 𝒜 where
  linkEmb := S.linkEmb
  matterEmb := S.matterEmb
  link e :=
    { left := (S.link e).left
      right := (S.link e).right
      left_right_commute := (S.link e).left_right_commute
      U := Matrix.of fun _ _ ↦ Z e
      Urev := Matrix.of fun _ _ ↦ Z e
      left_U := fun g ↦ by
        ext i j
        rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h.left, h.inv_eq,
          Matrix.mul_apply]
        simp [liftMatrix, Algebra.smul_def]
      right_U := fun g ↦ by
        ext i j
        rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h.right,
          Matrix.mul_apply]
        simp [liftMatrix, Algebra.smul_def, Algebra.commutes]
      left_Urev := fun g ↦ by
        ext i j
        rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h.left,
          Matrix.mul_apply]
        simp [liftMatrix, Algebra.smul_def, Algebra.commutes]
      right_Urev := fun g ↦ by
        ext i j
        rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h.right, h.inv_eq,
          Matrix.mul_apply]
        simp [liftMatrix, Algebra.smul_def] }
  matter v :=
    { charge := (S.matter v).charge
      ψ := 0
      ψdag := 0
      charge_ψdag := fun g ↦ by
        ext a
        simp
      charge_ψ := fun g ↦ by
        ext a
        simp }
  link_commute := S.link_commute
  matter_commute := S.matter_commute
  link_matter_commute := S.link_matter_commute

/-- **The flux of the sign variables through a closed path.** -/
def signFlux {x : V} (p : Λ.Path x x) : 𝒜 :=
  (signSystem h).wilsonLoop p

/-- The product of the sign variables along a path. -/
theorem wilsonLine_signSystem {x y : V} (p : Λ.Path x y) (i j : Unit) :
    (signSystem h).wilsonLine p i j = (p.steps.map fun s ↦ S.linkEmb s.1 (Z s.1)).prod := by
  induction p with
  | nil v => simp [wilsonLine_nil, Lattice.Path.steps]
  | forward e p ih =>
    rw [wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih,
      Lattice.Path.steps, List.map_cons, List.prod_cons]
    rfl
  | backward e p ih =>
    rw [wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, ih,
      Lattice.Path.steps, List.map_cons, List.prod_cons]
    rfl

theorem signFlux_eq {x : V} (p : Λ.Path x x) :
    signFlux h p = (p.steps.map fun s ↦ S.linkEmb s.1 (Z s.1)).prod := by
  rw [signFlux, wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, wilsonLine_signSystem]

/-- **The flux is gauge invariant.** -/
theorem conj_gauge_signFlux [Fintype V] [Fintype E] (g : V → G) {x : V} (p : Λ.Path x x) :
    conjAlgEquiv 𝕜 (S.gauge g) (signFlux h p) = signFlux h p :=
  (signSystem h).conj_gauge_wilsonLoop g p

/-- **The dressed flux**: if `z` acts as the parity of the fermions and `χ(z) = -1`, the sign `W`
that absorbs the strings maps the flux to itself times parities of links that touch the path, up to
a sign. -/
theorem exists_interlacingSign_mul_signFlux [LinearOrder V] [Fintype V] [Fintype E]
    [DecidableEq E] [Invertible (2 : 𝕜)] {τ : ∀ v, AM v} {z : G} {c : V → 𝕜}
    (hz : S.IsParityElement τ z c) (hχ : χ z = -1) {x : V} (p : Λ.Path x x) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ S.interlacingSign z * signFlux h p * S.interlacingSign z =
      ε • (signFlux h p * S.centralParityOn z p.interlaced) := by
  have h1 : (signSystem h).IsParityElement τ z c :=
    { mem_center := hz.mem_center
      mul_self := hz.mul_self
      neg_one := hχ
      right_eq_left := hz.right_eq_left
      charge := hz.charge
      sign_mul_self := hz.sign_mul_self
      string := fun v ↦
        { mul_self := (hz.string v).mul_self
          mem_invariants := (hz.string v).mem_invariants
          anticomm_ψ := fun a ↦ by
            change τ v * 0 = -(0 * τ v)
            rw [mul_zero, zero_mul, neg_zero]
          anticomm_ψdag := fun a ↦ by
            change τ v * 0 = -(0 * τ v)
            rw [mul_zero, zero_mul, neg_zero] } }
  exact h1.exists_interlacingSign_mul_wilsonLoop p

end GaugeSystem

end LGT

end
