/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System

/-!
# Wilson lines, Wilson loops and hopping terms

The Wilson line of a path is the ordered product of the link variables along it, inverted on
the links followed backwards. Under a gauge transformation `g` it is multiplied on the left by
`D(g(x))⁻¹` at its starting vertex `x` and on the right by `D(g(y))` at its end vertex `y`.
Two gauge-invariant observables follow: the trace of the Wilson line of a closed path, and the
contraction of a Wilson line with a creation multiplet at its start and an annihilation
multiplet at its end.

For a single link these are the magnetic and the gauge–matter terms of the Kogut–Susskind
Hamiltonian: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390) for the plaquette
term `Tr(U₁ U₂ U₃† U₄†)` and `Hint` (lines 343–351) for `ψ†_x U ψ_y`; their gauge invariance
is asserted at lines 360–367 and 397.

## Main definitions

* `LGT.GaugeSystem.wilsonLine` — the Wilson line of a path, a matrix of observables.
* `LGT.GaugeSystem.wilsonLoop` — the trace of the Wilson line of a closed path.
* `LGT.GaugeSystem.hopping` — a creation multiplet, a Wilson line and an annihilation multiplet,
  contracted.

## Main results

* `LGT.GaugeSystem.wilsonLine_reverse_mul`, `LGT.GaugeSystem.wilsonLine_mul_wilsonLine_reverse`
  — for untruncated links, the Wilson line of the reversed path is the inverse of the Wilson
  line.
* `LGT.GaugeSystem.conj_gauge_wilsonLine` — covariance of Wilson lines.
* `LGT.GaugeSystem.conj_gauge_wilsonLoop` — Wilson loops are gauge invariant.
* `LGT.GaugeSystem.conj_gauge_contract` — contractions of covariant multiplets with a Wilson line
  are gauge invariant.
* `LGT.GaugeSystem.conj_gauge_hopping` — hopping terms are gauge invariant.
-/

open Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- The Wilson line of a path: the ordered product of the link variables along the path, the
inverse link variable standing for a link followed backwards. -/
def wilsonLine : ∀ {x y : V}, Λ.Path x y → Matrix n n 𝒜
  | _, _, .nil _ => 1
  | _, _, .forward e p => S.U e * wilsonLine p
  | _, _, .backward e p => S.Urev e * wilsonLine p

@[simp]
theorem wilsonLine_nil (v : V) : S.wilsonLine (.nil v : Λ.Path v v) = 1 :=
  rfl

@[simp]
theorem wilsonLine_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    S.wilsonLine (.forward e p) = S.U e * S.wilsonLine p :=
  rfl

@[simp]
theorem wilsonLine_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    S.wilsonLine (.backward e p) = S.Urev e * S.wilsonLine p :=
  rfl

/-- The Wilson line of a concatenation is the product of the Wilson lines. -/
theorem wilsonLine_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    S.wilsonLine (p.append q) = S.wilsonLine p * S.wilsonLine q
  | _, _, _, .nil _, q => by simp [Lattice.Path.append]
  | _, _, _, .forward e p, q => by
    simp [Lattice.Path.append, wilsonLine_append p q, Matrix.mul_assoc]
  | _, _, _, .backward e p, q => by
    simp [Lattice.Path.append, wilsonLine_append p q, Matrix.mul_assoc]

/-- The Wilson line of a path followed backwards after the link `e`: the Wilson line of the
reversed path, then the reverse link variable of `e`. -/
theorem wilsonLine_reverse_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    S.wilsonLine (Lattice.Path.forward e p).reverse = S.wilsonLine p.reverse * S.Urev e := by
  rw [Lattice.Path.reverse, wilsonLine_append, wilsonLine_backward, wilsonLine_nil,
    Matrix.mul_one]

theorem wilsonLine_reverse_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    S.wilsonLine (Lattice.Path.backward e p).reverse = S.wilsonLine p.reverse * S.U e := by
  rw [Lattice.Path.reverse, wilsonLine_append, wilsonLine_forward, wilsonLine_nil,
    Matrix.mul_one]

/-- **The Wilson line of the reversed path is a left inverse of the Wilson line**, when every
link is untruncated. -/
theorem wilsonLine_reverse_mul (h : ∀ e, (S.link e).IsInvertible) :
    ∀ {x y : V} (p : Λ.Path x y), S.wilsonLine p.reverse * S.wilsonLine p = 1
  | _, _, .nil _ => by simp
  | _, _, .forward e p => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.Urev e), S.Urev_mul_U e (h e), Matrix.one_mul,
      wilsonLine_reverse_mul h p]
  | _, _, .backward e p => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.U e), S.U_mul_Urev e (h e), Matrix.one_mul,
      wilsonLine_reverse_mul h p]

/-- **The Wilson line of the reversed path is a right inverse of the Wilson line**, when every
link is untruncated. -/
theorem wilsonLine_mul_wilsonLine_reverse (h : ∀ e, (S.link e).IsInvertible) :
    ∀ {x y : V} (p : Λ.Path x y), S.wilsonLine p * S.wilsonLine p.reverse = 1
  | _, _, .nil _ => by simp
  | _, _, .forward e p => by
    rw [wilsonLine_reverse_forward, wilsonLine_forward, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.wilsonLine p), wilsonLine_mul_wilsonLine_reverse h p,
      Matrix.one_mul, S.U_mul_Urev e (h e)]
  | _, _, .backward e p => by
    rw [wilsonLine_reverse_backward, wilsonLine_backward, Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.wilsonLine p), wilsonLine_mul_wilsonLine_reverse h p,
      Matrix.one_mul, S.Urev_mul_U e (h e)]

/-- The Wilson loop of a closed path: the trace of its Wilson line. -/
def wilsonLoop {x : V} (p : Λ.Path x x) : 𝒜 :=
  (S.wilsonLine p).trace

/-- The creation multiplet of the vertex `x`, as observables. -/
def creation (x : V) : n → 𝒜 :=
  S.matterEmb x ∘ (S.matter x).ψdag

/-- The annihilation multiplet of the vertex `y`, as observables. -/
def annihilation (y : V) : n → 𝒜 :=
  S.matterEmb y ∘ (S.matter y).ψ

/-- The hopping term along a path from `x` to `y`: `Σ_{a b} ψdag_a(x) W_{ab} ψ_b(y)` with `W`
the Wilson line of the path. For a single link this is `ψ†_x U ψ_y`
(arXiv:1409.3085v2, `Hint`, lines 343–351). -/
def hopping {x y : V} (p : Λ.Path x y) : 𝒜 :=
  S.creation x ⬝ᵥ (S.wilsonLine p *ᵥ S.annihilation y)

section Unit

variable {w : 𝒜ˣ} {g : V → G}

/-- **Covariance of Wilson lines** under a unit acting on the links as the gauge transformation `g`:
the Wilson line of a path from `x` to `y` becomes `D(g(x))⁻¹ W D(g(y))`. -/
theorem conj_wilsonLine
    (hw : ∀ e a, conjAlgEquiv 𝕜 w (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a)) : ∀ {x y : V} (p : Λ.Path x y),
    (conjAlgEquiv 𝕜 w).mapMatrix (S.wilsonLine p) =
      liftMatrix 𝒜 (D (g x)⁻¹) * S.wilsonLine p * liftMatrix 𝒜 (D (g y))
  | _, _, .nil v => by
    rw [wilsonLine_nil, map_one, Matrix.mul_one, GaugeLink.liftMatrix_inv_mul_liftMatrix]
  | _, _, .forward e p => by
    rw [wilsonLine_forward, map_mul, S.conj_U hw, conj_wilsonLine hw p]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftMatrix 𝒜 (D (g (Λ.dst e)))),
      GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.one_mul]
  | _, _, .backward e p => by
    rw [wilsonLine_backward, map_mul, S.conj_Urev hw, conj_wilsonLine hw p]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (liftMatrix 𝒜 (D (g (Λ.src e)))),
      GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.one_mul]

/-- **Wilson loops are invariant** under a unit acting on the links as a gauge transformation. -/
theorem conj_wilsonLoop
    (hw : ∀ e a, conjAlgEquiv 𝕜 w (S.linkEmb e a) =
      S.linkEmb e (conjAlgEquiv 𝕜 (S.linkAct e g) a)) {x : V} (p : Λ.Path x x) :
    conjAlgEquiv 𝕜 w (S.wilsonLoop p) = S.wilsonLoop p := by
  have h : conjAlgEquiv 𝕜 w (S.wilsonLoop p) =
      ((conjAlgEquiv 𝕜 w).mapMatrix (S.wilsonLine p)).trace := by
    simp [wilsonLoop, Matrix.trace, map_sum]
  rw [h, S.conj_wilsonLine hw, wilsonLoop,
    trace_liftMatrix_mul_mul (by rw [← map_mul, mul_inv_cancel, map_one])]

end Unit

section Gauge

variable [Fintype V] [Fintype E]

/-- **Covariance of Wilson lines.** Under the gauge transformation `g`, the Wilson line of a path
from `x` to `y` becomes `D(g(x))⁻¹ W D(g(y))`. -/
theorem conj_gauge_wilsonLine (g : V → G) {x y : V} (p : Λ.Path x y) :
    (conjAlgEquiv 𝕜 (S.gauge g)).mapMatrix (S.wilsonLine p) =
      liftMatrix 𝒜 (D (g x)⁻¹) * S.wilsonLine p * liftMatrix 𝒜 (D (g y)) :=
  S.conj_wilsonLine (S.conj_gauge_linkEmb g) p

/-- **Wilson loops are gauge invariant.** Source: arXiv:1409.3085v2, line 397. -/
theorem conj_gauge_wilsonLoop (g : V → G) {x : V} (p : Λ.Path x x) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.wilsonLoop p) = S.wilsonLoop p :=
  S.conj_wilsonLoop (S.conj_gauge_linkEmb g) p

theorem conj_gauge_creation (g : V → G) (x : V) :
    conjAlgEquiv 𝕜 (S.gauge g) ∘ S.creation x = S.creation x ᵥ* liftMatrix 𝒜 (D (g x)) := by
  funext a
  have h := congrFun ((S.matter x).charge_ψdag (g x)) a
  simp only [Function.comp_apply] at h
  simp only [creation, Function.comp_apply, conj_gauge_matterEmb, matterAct_apply, h,
    Matrix.vecMul, dotProduct, map_sum, map_mul, liftMatrix_apply, AlgHom.commutes]

theorem conj_gauge_annihilation (g : V → G) (y : V) :
    conjAlgEquiv 𝕜 (S.gauge g) ∘ S.annihilation y =
      liftMatrix 𝒜 (D (g y)⁻¹) *ᵥ S.annihilation y := by
  funext a
  have h := congrFun ((S.matter y).charge_ψ (g y)) a
  simp only [Function.comp_apply] at h
  simp only [annihilation, Function.comp_apply, conj_gauge_matterEmb, matterAct_apply, h,
    Matrix.mulVec, dotProduct, map_sum, map_mul, liftMatrix_apply, AlgHom.commutes]

/-- **Contractions of covariant multiplets with a Wilson line are gauge invariant**: if the row
`ψd` transforms as `ψd ↦ ψd D(g(x))` and the column `ψ'` as `ψ' ↦ D(g(y))⁻¹ ψ'`, then
`ψd ⬝ W(p) ψ'` is invariant for every path `p` from `x` to `y`. -/
theorem conj_gauge_contract (g : V → G) {x y : V} (p : Λ.Path x y) (ψd ψ' : n → 𝒜)
    (hd : conjAlgEquiv 𝕜 (S.gauge g) ∘ ψd = ψd ᵥ* liftMatrix 𝒜 (D (g x)))
    (h : conjAlgEquiv 𝕜 (S.gauge g) ∘ ψ' = liftMatrix 𝒜 (D (g y)⁻¹) *ᵥ ψ') :
    conjAlgEquiv 𝕜 (S.gauge g) (ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ')) = ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ') := by
  have h' : conjAlgEquiv 𝕜 (S.gauge g) (ψd ⬝ᵥ (S.wilsonLine p *ᵥ ψ')) =
      (conjAlgEquiv 𝕜 (S.gauge g) ∘ ψd) ⬝ᵥ
        ((conjAlgEquiv 𝕜 (S.gauge g)).mapMatrix (S.wilsonLine p) *ᵥ
          (conjAlgEquiv 𝕜 (S.gauge g) ∘ ψ')) := by
    simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Function.comp_apply,
      AlgEquiv.mapMatrix_apply, Matrix.map_apply]
  rw [h', hd, h, conj_gauge_wilsonLine, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 2
  simp only [Matrix.mul_assoc]
  rw [GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.mul_one, ← Matrix.mul_assoc,
    GaugeLink.liftMatrix_mul_liftMatrix_inv, Matrix.one_mul]

/-- **Hopping terms are gauge invariant.** Source: arXiv:1409.3085v2, lines 360–367. -/
theorem conj_gauge_hopping (g : V → G) {x y : V} (p : Λ.Path x y) :
    conjAlgEquiv 𝕜 (S.gauge g) (S.hopping p) = S.hopping p :=
  S.conj_gauge_contract g p _ _ (S.conj_gauge_creation g x) (S.conj_gauge_annihilation g y)

end Gauge

end GaugeSystem

end LGT
