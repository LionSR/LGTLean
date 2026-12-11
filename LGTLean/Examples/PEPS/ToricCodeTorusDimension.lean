/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.ToricCodeTorus
import LGTLean.Examples.Z2Square.TorusGroundSpace

/-!
# The ground space of TNLean's toric code on the checkerboard lattice has dimension four

`LGTLean/Examples/PEPS/ToricCodeTorus.lean` transports the four closures of TNLean's primal
toric-code tensor on the `w × h` torus into the gauge-invariant ground space
`LGT.Z2.checkerboardGroundSpace w h` of the `ℤ₂` gauge theory on the checkerboard lattice, and
proves that this space has dimension at least four. This file proves the converse: the ground
space has dimension exactly four, and the four transported closures are a basis of it.

The missing piece is the first homology of the checkerboard torus with `ℤ₂` coefficients, made
concrete. A flat configuration `g` (every plaquette holonomy `1`) whose two seam fluxes
`LGT.Z2.checkerboardSeam g` are trivial is a pure gauge. Choosing the gauge transformation on the
white vertex `v` to be its value on the black vertex `v` times `g (v, 1)` reduces this to a flat
connection on the black sublattice, the rectangular torus `ZMod w × ZMod h` with the horizontal
signs `g ((x + 1, y), 0) g ((x, y), 1)` and the vertical signs `g ((x, y + 1), 2) g ((x, y), 1)`;
the links `(v, 3)` are then fixed by the plaquettes. On the rectangular torus a flat connection
whose row and column have trivial holonomy is integrated along the column `x = 0` and then along
the rows (`LGT.Z2.torus_exists_eq_mul_of_flat`), the argument of
`LGT.Z2.exists_gaugeAct_of_flat` for the `L × L` torus with two periods. Since the seam fluxes are
gauge invariant, the flat configurations fall into exactly four gauge orbits, labelled by the
seam fluxes, each of which occurs because TNLean's flux state of that flux is nonzero. A ground
state, which is supported on flat configurations and constant on gauge orbits
(`LGT.Z2.mem_physical_inf_iInf_ker_iff`), is therefore a combination of the four transported
flux states, and these are combinations of the four closures.

The gauge transformations fixing the trivial configuration are the two constants, because the
checkerboard torus is connected; so the gauge average of the trivial configuration is twice the
transported flux state of trivial flux, and by `LGT.Z2.configBasis_repr_gaugeSum_one` its
coefficients are those of the toric-code state of arXiv:1407.1025.

Sources are those of `LGTLean/Examples/PEPS/ToricCodeTorus.lean`: arXiv:1407.1025,
`gauge_manualbib.tex` lines 249–283 (the weak-coupling `ℤ₂` gauge theory is the toric code, a
projected entangled pair state of bond dimension 2) and lines 259–265 (the gauge average of the
trivial configuration); arXiv:1409.3085v2, lines 603–605. The four-fold degeneracy is stated in
neither source; the classical reference is A. Yu. Kitaev, Ann. Phys. 303 (2003) 2, Section 3.
Here it is proved, not cited.

**Scope restriction (`ℤ₂`, checkerboard torus):** the degeneracy is proved for the group `ℤ₂` on
the square lattice of the checkerboard torus `ℤ² / ⟨(w, -w), (h, h)⟩`. See
`docs/paper-gaps/z2_square_scope.tex`.

The integration on the rectangular torus `ZMod w × ZMod h` mentions no gauge theory; it is
stated here while the square-torus argument of `LGTLean/Examples/Z2Square/TorusGroundSpace.lean`
is not yet rewritten on top of it.

## Main definitions

* `LGT.Z2.cyclicPrefixProd` — the product of the values of a function on `ZMod n` before `x`.
* `LGT.Z2.checkerboardGroundBasis` — the basis of the ground space given by TNLean's closures.

## Main results

* `LGT.Z2.torus_exists_eq_mul_of_flat` — a flat connection with trivial row and column holonomies
  on a rectangular torus is a coboundary.
* `LGT.Z2.exists_gaugeAct_one_of_checkerboardSeam_eq_one` — a flat configuration of the
  checkerboard torus with trivial seam fluxes is a pure gauge.
* `LGT.Z2.exists_gaugeAct_of_checkerboardSeam_eq` — the seam fluxes classify the flat
  configurations up to gauge.
* `LGT.Z2.checkerboardGroundSpace_le_span_toricCodeFluxState`,
  `LGT.Z2.span_checkerboardState_toricCodeTorusState` — TNLean's flux states and closures span
  the ground space.
* `LGT.Z2.finrank_checkerboardGroundSpace` — the ground space has dimension four.
* `LGT.Z2.gaugeSum_one_eq_checkerboardState_toricCodeFluxState_one` — the gauge average of the
  trivial configuration is twice the transported flux state of trivial flux.
-/

open scoped TensorProduct
open ManyBody Finset TNLean.PEPS

noncomputable section

namespace LGT

namespace Z2

/-! ### Integration on a rectangular torus -/

section Integration

variable {n : ℕ}

/-- A function on `ZMod n` that does not change under `x ↦ x + 1` is constant. -/
theorem apply_eq_apply_zero_of_add_one [NeZero n] {α : Type*} (f : ZMod n → α)
    (hf : ∀ x, f (x + 1) = f x) (x : ZMod n) : f x = f 0 := by
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = a
  induction a with
  | zero => rw [Nat.cast_zero]
  | succ a ih => rw [Nat.cast_succ, hf, ih]

/-- The product `f 0 * f 1 * ⋯ * f (x - 1)` of the values of `f` before `x`, with `x` read as
an integer between `0` and `n - 1`. -/
def cyclicPrefixProd {M : Type*} [CommMonoid M] (f : ZMod n → M) (x : ZMod n) : M :=
  ∏ s ∈ range x.val, f s

variable {M : Type*} [CommMonoid M] (f : ZMod n → M)

theorem cyclicPrefixProd_zero : cyclicPrefixProd f 0 = 1 := by
  simp [cyclicPrefixProd]

variable [NeZero n]

/-- When the product of all values of `f` is `1`, the prefix product at the residue of `a` is
the product of the first `a` values. -/
theorem cyclicPrefixProd_natCast (hf : ∏ s, f s = 1) (a : ℕ) :
    cyclicPrefixProd f a = ∏ s ∈ range a, f s := by
  have hq : ∀ b q : ℕ, ∏ s ∈ range (b + n * q), f s = ∏ s ∈ range b, f s := fun b q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← add_assoc, prod_range_add, prod_range_natCast_add, hf, mul_one, ih]
  rw [cyclicPrefixProd, ZMod.val_natCast, ← hq (a % n) (a / n), Nat.mod_add_div]

theorem cyclicPrefixProd_add_one (hf : ∏ s, f s = 1) (x : ZMod n) :
    cyclicPrefixProd f (x + 1) = cyclicPrefixProd f x * f x := by
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_succ, cyclicPrefixProd_natCast f hf,
    cyclicPrefixProd_natCast f hf, prod_range_succ]

end Integration

section RectangleTorus

variable {w h : ℕ} [NeZero w] [NeZero h]

private theorem units_eq_of_mul_mul_mul_eq_one' : ∀ p q r : ℤˣ, p * q * p * r = 1 → q = r := by
  decide

private theorem units_eq_prefix : ∀ c r f : ℤˣ, f = c * r * (c * (r * f)) := by
  decide

private theorem units_eq_base : ∀ c b : ℤˣ, b = c * 1 * (c * b * 1) := by
  decide

private theorem units_eq_step : ∀ A B A' c r c' r' : ℤˣ, A * B * A' * (c * r * (c' * r')) = 1 →
    B = c * (r * A) * (c' * (r' * A')) := by
  decide

/-- **A flat connection with trivial windings on a rectangular torus is a pure gauge.** Let
`a (x, y)` be a sign on the horizontal link from `(x, y)` to `(x + 1, y)` and `b (x, y)` one on
the vertical link from `(x, y)` to `(x, y + 1)` of the `w × h` torus. If the holonomy of every
plaquette is `1`, every row has holonomy `1` and the column `x = 0` has holonomy `1`, then
`a` and `b` are the coboundary of a function `K` on the vertices: `K` is the holonomy along
the path up the column `x = 0` and then along a row. On the `L × L` torus this is the argument
of `LGT.Z2.exists_gaugeAct_of_flat`. -/
theorem torus_exists_eq_mul_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1)
    (hrow : ∀ y, ∏ x, a (x, y) = 1) (hcol : ∏ y, b (0, y) = 1) :
    ∃ K : ZMod w × ZMod h → ℤˣ, ∀ x y,
      a (x, y) = K (x, y) * K (x + 1, y) ∧ b (x, y) = K (x, y) * K (x, y + 1) := by
  refine ⟨fun v ↦
    cyclicPrefixProd (fun t ↦ b (0, t)) v.2 * cyclicPrefixProd (fun s ↦ a (s, v.2)) v.1,
    fun x y ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [cyclicPrefixProd_add_one _ (hrow y)]
    exact units_eq_prefix _ _ _
  · dsimp only
    rw [← ZMod.natCast_zmod_val x]
    generalize x.val = m
    induction m with
    | zero =>
      rw [Nat.cast_zero, cyclicPrefixProd_zero, cyclicPrefixProd_zero,
        cyclicPrefixProd_add_one _ hcol]
      exact units_eq_base _ _
    | succ m ih =>
      rw [Nat.cast_succ, cyclicPrefixProd_add_one _ (hrow y),
        cyclicPrefixProd_add_one _ (hrow (y + 1))]
      exact units_eq_step _ _ _ _ _ _ _ (ih ▸ hflat _ _)

/-- In a flat connection every row has the same holonomy. -/
theorem torus_prod_row_eq_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1) (y y' : ZMod h) :
    ∏ x, a (x, y) = ∏ x, a (x, y') := by
  have hstep : ∀ y, ∏ x, a (x, y + 1) = ∏ x, a (x, y) := fun y ↦ by
    have h1 : ∏ x, (a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y)) = 1 :=
      prod_eq_one fun x _ ↦ hflat x y
    have h2 : ∏ x, b (x + 1, y) = ∏ x, b (x, y) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    simp only [prod_mul_distrib, h2] at h1
    exact units_eq_of_mul_mul_mul_eq_one _ _ _ h1
  rw [apply_eq_apply_zero_of_add_one (fun y ↦ ∏ x, a (x, y)) hstep y,
    apply_eq_apply_zero_of_add_one (fun y ↦ ∏ x, a (x, y)) hstep y']

/-- In a flat connection every column has the same holonomy. -/
theorem torus_prod_column_eq_of_flat (a b : ZMod w × ZMod h → ℤˣ)
    (hflat : ∀ x y, a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y) = 1) (x x' : ZMod w) :
    ∏ y, b (x, y) = ∏ y, b (x', y) := by
  have hstep : ∀ x, ∏ y, b (x + 1, y) = ∏ y, b (x, y) := fun x ↦ by
    have h1 : ∏ y, (a (x, y) * b (x + 1, y) * a (x, y + 1) * b (x, y)) = 1 :=
      prod_eq_one fun y _ ↦ hflat x y
    have h2 : ∏ y, a (x, y + 1) = ∏ y, a (x, y) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    simp only [prod_mul_distrib, h2] at h1
    exact units_eq_of_mul_mul_mul_eq_one' _ _ _ h1
  rw [apply_eq_apply_zero_of_add_one (fun x ↦ ∏ y, b (x, y)) hstep x,
    apply_eq_apply_zero_of_add_one (fun x ↦ ∏ y, b (x, y)) hstep x']

end RectangleTorus

/-! ### Pure gauges on the checkerboard torus -/

section Checkerboard

variable {w h : ℕ}

theorem fluxMap_checkerboardPlaquette_false (g : TorusVertex w h × Fin 4 → ℤˣ)
    (v : TorusVertex w h) :
    fluxMap (checkerboardTorus w h) checkerboardPlaquette g (v, false) =
      g (v, 0) * (g ((v.1, v.2 + 1), 3))⁻¹ * g ((v.1, v.2 + 1), 2) * (g (v, 1))⁻¹ :=
  holonomy_upPlaquette g v

theorem fluxMap_checkerboardPlaquette_true (g : TorusVertex w h × Fin 4 → ℤˣ)
    (v : TorusVertex w h) :
    fluxMap (checkerboardTorus w h) checkerboardPlaquette g (v, true) =
      g (v, 1) * (g ((v.1 + 1, v.2), 0))⁻¹ * g ((v.1 + 1, v.2), 3) * (g (v, 2))⁻¹ :=
  holonomy_rightPlaquette g v

private theorem units_flat : ∀ A B C D E F G H : ℤˣ, A * H⁻¹ * C * D⁻¹ = 1 →
    F * E⁻¹ * H * G⁻¹ = 1 → A * B * (C * D) * (E * F) * (G * B) = 1 := by
  decide

private theorem units_link : ∀ G₀ G₁ K₀ K₁ : ℤˣ, G₀ * G₁ = K₀ * K₁ →
    G₀ = K₁ * (K₀ * G₁)⁻¹ := by
  decide

private theorem units_link_one : ∀ G₁ K₀ : ℤˣ, G₁ = K₀ * (K₀ * G₁)⁻¹ := by
  decide

private theorem units_link_three : ∀ B E F G H K₀ K₁ K₂ : ℤˣ, F * E⁻¹ * H * G⁻¹ = 1 →
    E * F = K₁ * K₂ → G * B = K₀ * K₁ → H = K₂ * (K₀ * B)⁻¹ := by
  decide

variable [NeZero w] [NeZero h]

/-- **A flat configuration with trivial seam fluxes is a pure gauge** on the checkerboard
torus. With `K` the integral, along the black sublattice, of the flat connection
`a (x, y) = g ((x + 1, y), 0) g ((x, y), 1)`, `b (x, y) = g ((x, y + 1), 2) g ((x, y), 1)`
(`LGT.Z2.torus_exists_eq_mul_of_flat`), the gauge transformation is `K` on the black vertex `v` and
`K v g (v, 1)` on the white vertex `v`; the plaquettes give the links `(v, 3)`, and the seam
fluxes are the holonomies of the row `y = -1` and of the column `x = -1` of `(a, b)`. -/
theorem exists_gaugeAct_one_of_checkerboardSeam_eq_one (g : TorusVertex w h × Fin 4 → ℤˣ)
    (hflat : ∀ p, fluxMap (checkerboardTorus w h) checkerboardPlaquette g p = 1)
    (hs : checkerboardSeam g = 1) :
    ∃ k, g = GroupElement.gaugeAct (Λ := checkerboardTorus w h) k 1 := by
  have hup := fun v ↦ (fluxMap_checkerboardPlaquette_false g v).symm.trans (hflat (v, false))
  have hright := fun v ↦ (fluxMap_checkerboardPlaquette_true g v).symm.trans (hflat (v, true))
  have hab : ∀ x y, g ((x + 1, y), 0) * g ((x, y), 1) * (g ((x + 1, y + 1), 2) *
      g ((x + 1, y), 1)) * (g ((x + 1, y + 1), 0) * g ((x, y + 1), 1)) *
      (g ((x, y + 1), 2) * g ((x, y), 1)) = 1 := fun x y ↦
    units_flat _ _ _ _ _ _ _ _ (hup (x + 1, y)) (hright (x, y + 1))
  have hrow : ∀ y, ∏ x, g ((x + 1, y), 0) * g ((x, y), 1) = 1 := fun y ↦ by
    rw [torus_prod_row_eq_of_flat (fun u ↦ g ((u.1 + 1, u.2), 0) * g (u, 1))
      (fun u ↦ g ((u.1, u.2 + 1), 2) * g (u, 1)) hab y (-1)]
    have := congrArg Prod.fst hs
    simp only [checkerboardSeam, Prod.fst_one, add_eq_zero_iff_eq_neg, Fintype.prod_prod_type,
      Fintype.prod_ite_eq'] at this
    have hsh : ∏ x : ZMod w, g ((x + 1, -1), 0) = ∏ x, g ((x, -1), 0) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    dsimp only
    rw [prod_mul_distrib, hsh, ← prod_mul_distrib]
    exact this
  have hcol : ∏ y, g ((0, y + 1), 2) * g ((0, y), 1) = 1 := by
    rw [torus_prod_column_eq_of_flat (fun u ↦ g ((u.1 + 1, u.2), 0) * g (u, 1))
      (fun u ↦ g ((u.1, u.2 + 1), 2) * g (u, 1)) hab 0 (-1)]
    have := congrArg Prod.snd hs
    simp only [checkerboardSeam, Prod.snd_one, add_eq_zero_iff_eq_neg,
      Fintype.prod_prod_type_right, Fintype.prod_ite_eq'] at this
    have hsh : ∏ y : ZMod h, g ((-1, y + 1), 2) = ∏ y, g ((-1, y), 2) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    dsimp only
    rw [prod_mul_distrib, hsh, mul_comm, ← prod_mul_distrib]
    simpa only [Int.units_inv_eq_self] using this
  obtain ⟨K, hK⟩ := torus_exists_eq_mul_of_flat (fun u ↦ g ((u.1 + 1, u.2), 0) * g (u, 1))
    (fun u ↦ g ((u.1, u.2 + 1), 2) * g (u, 1)) hab hrow hcol
  refine ⟨fun p ↦ if p.2 then K p.1 * g (p.1, 1) else K p.1, funext fun e ↦ ?_⟩
  obtain ⟨⟨x, y⟩, i⟩ := e
  obtain ⟨x, rfl⟩ : ∃ x', x' + 1 = x := ⟨x - 1, sub_add_cancel x 1⟩
  obtain ⟨y, rfl⟩ : ∃ y', y' + 1 = y := ⟨y - 1, sub_add_cancel y 1⟩
  simp only [GroupElement.gaugeAct, Pi.one_apply]
  fin_cases i <;> simp only [checkerboardOffset, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Prod.mk_sub_mk, add_sub_cancel_right, sub_zero, ite_true, ite_false, Bool.false_eq_true,
    mul_one]
  · exact units_link _ _ _ _ (hK x (y + 1)).1
  · exact units_link_one _ _
  · exact units_link _ _ _ _ (hK (x + 1) y).2
  · exact units_link_three _ _ _ _ _ _ _ _ (hright (x, y + 1)) (hK x (y + 1)).1 (hK x y).2

/-- **The seam fluxes classify the flat configurations up to gauge**: two flat configurations of
the checkerboard torus with the same seam fluxes are gauge equivalent. -/
theorem exists_gaugeAct_of_checkerboardSeam_eq {g g' : TorusVertex w h × Fin 4 → ℤˣ}
    (hg : ∀ p, fluxMap (checkerboardTorus w h) checkerboardPlaquette g p = 1)
    (hg' : ∀ p, fluxMap (checkerboardTorus w h) checkerboardPlaquette g' p = 1)
    (hs : checkerboardSeam g = checkerboardSeam g') :
    ∃ k, g' = GroupElement.gaugeAct (Λ := checkerboardTorus w h) k g := by
  have hgg : g * g = 1 := funext fun e ↦ Int.units_mul_self (g e)
  obtain ⟨k, hk⟩ := exists_gaugeAct_one_of_checkerboardSeam_eq_one (g' * g)
    (fun p ↦ by rw [fluxMap_mul, Pi.mul_apply, hg p, hg' p, one_mul])
    (by rw [checkerboardSeam_mul, ← hs, ← checkerboardSeam_mul, hgg, Prod.ext_iff]
        simp [checkerboardSeam])
  refine ⟨k, ?_⟩
  rw [gaugeAct_eq_mul, ← hk, mul_assoc, hgg, mul_one]

/-- Every seam flux occurs: TNLean's flux state of seam flux `q` is nonzero, so it has a
compatible configuration of seam flux `q`. -/
theorem exists_checkerboardConfig_seamFlux (q : ToricCodeGroup × ToricCodeGroup) :
    ∃ g : TorusVertex w h × Fin 4 → ℤˣ,
      (∀ p, fluxMap (checkerboardTorus w h) checkerboardPlaquette g p = 1) ∧
        toricCodeSeamFlux (checkerboardConfig g) = q := by
  classical
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp (toricCodeFluxState_ne_zero (width := w) (height := h) q)
  rw [toricCodeFluxState_apply] at hσ
  obtain ⟨hc, hq⟩ := of_not_not (mt (fun h ↦ ite_eq_right_iff.mpr fun h' ↦ (h h').elim) hσ)
  refine ⟨checkerboardConfigEquiv.symm σ, ?_⟩
  have hσ' : checkerboardConfig (checkerboardConfigEquiv.symm σ) = σ :=
    checkerboardConfigEquiv.apply_symm_apply σ
  rw [← isToricCodeBondCompatible_checkerboardConfig_iff, hσ']
  exact ⟨hc, hq⟩

theorem checkerboardSeam_eq_of_toricCodeSeamFlux_eq {g g' : TorusVertex w h × Fin 4 → ℤˣ}
    (hs : toricCodeSeamFlux (checkerboardConfig g) = toricCodeSeamFlux (checkerboardConfig g')) :
    checkerboardSeam g = checkerboardSeam g' := by
  rw [toricCodeSeamFlux_checkerboardConfig, toricCodeSeamFlux_checkerboardConfig] at hs
  exact Function.Injective.prodMap unitsMulEquiv.injective unitsMulEquiv.injective hs

end Checkerboard

/-! ### The dimension of the ground space -/

section Dimension

variable {w h : ℕ} [NeZero w] [NeZero h]

local notation "𝓢" => StateSpace (TorusVertex w h × Bool) (TorusVertex w h × Fin 4)

/-- **TNLean's flux states span the ground space**: a ground state is the combination
`Σ_q ψ(g_q) σ_q`, where `σ_q` is the transport of TNLean's flux state of seam flux `q` and `g_q`
is any flat configuration of seam flux `q`. -/
theorem checkerboardGroundSpace_le_span_toricCodeFluxState :
    checkerboardGroundSpace w h ≤ Submodule.span ℂ (Set.range fun q ↦
      checkerboardState w h (toricCodeFluxState q)) := by
  classical
  intro ψ hψ
  rw [mem_physical_inf_iInf_ker_iff] at hψ
  obtain ⟨hflat, hgauge⟩ := hψ
  choose G hG using exists_checkerboardConfig_seamFlux (w := w) (h := h)
  have hψ : ψ = ∑ q, (configBasis _ _).repr ψ (fun _ ↦ (), G q) •
      checkerboardState w h (toricCodeFluxState q) := by
    refine (configBasis _ _).ext_elem fun p ↦ ?_
    obtain ⟨m, g⟩ := p
    obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      configBasis_repr_checkerboardState, toricCodeFluxState_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hc : IsToricCodeBondCompatible (checkerboardConfig g)
    · simp only [hc, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [isToricCodeBondCompatible_checkerboardConfig_iff] at hc
      obtain ⟨k, hk⟩ := exists_gaugeAct_of_checkerboardSeam_eq
        (hG (toricCodeSeamFlux (checkerboardConfig g))).1 hc
        (checkerboardSeam_eq_of_toricCodeSeamFlux_eq (hG _).2)
      exact (congrArg (fun g' ↦ (configBasis _ _).repr ψ (fun _ ↦ (), g')) hk).trans
        (hgauge k (fun _ ↦ (), G _))
    · simp only [hc, false_and, ite_false, Finset.sum_const_zero]
      by_contra hne
      exact hc ((isToricCodeBondCompatible_checkerboardConfig_iff g).mpr (hflat _ hne))
  rw [hψ]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

theorem card_toricCodeGroup_prod : Fintype.card (ToricCodeGroup × ToricCodeGroup) = 4 := by
  simp [ToricCodeGroup]

/-- **The ground space of the toric code on the checkerboard lattice has dimension four**: the
flat configurations fall into four gauge orbits, one for each value of the two seam fluxes. -/
theorem finrank_checkerboardGroundSpace :
    Module.finrank ℂ (checkerboardGroundSpace w h) = 4 := by
  have := Module.Finite.span_of_finite ℂ
    (Set.finite_range fun q ↦ checkerboardState w h (toricCodeFluxState q))
  refine le_antisymm ?_ four_le_finrank_checkerboardGroundSpace
  calc Module.finrank ℂ (checkerboardGroundSpace w h)
      ≤ (Set.range fun q ↦ checkerboardState w h (toricCodeFluxState q)).finrank ℂ :=
        Submodule.finrank_mono checkerboardGroundSpace_le_span_toricCodeFluxState
    _ ≤ Fintype.card (ToricCodeGroup × ToricCodeGroup) := finrank_range_le_card _
    _ = 4 := card_toricCodeGroup_prod

/-- The transport of each flux state is a combination of the transports of TNLean's four
closures, by the Fourier formula defining `toricCodeFluxState`. -/
theorem checkerboardState_toricCodeFluxState_mem_span (q : ToricCodeGroup × ToricCodeGroup) :
    checkerboardState w h (toricCodeFluxState q) ∈ Submodule.span ℂ
      (Set.range fun p : ToricCodeGroup × ToricCodeGroup ↦
        checkerboardState w h (toricCodeTorusState p.1 p.2)) := by
  rw [show toricCodeFluxState q = (4 : ℂ)⁻¹ • ∑ a, ∑ b : ToricCodeGroup,
      (toricCodeSeamCharacter a q.1 * toricCodeSeamCharacter b q.2) • toricCodeTorusState a b from
    funext fun σ ↦ by simp [toricCodeFluxState, Finset.sum_apply], map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
  rw [map_sum]
  exact Submodule.sum_mem _ fun b _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

/-- **TNLean's closures span the ground space** of the toric code on the checkerboard
lattice. -/
theorem span_checkerboardState_toricCodeTorusState :
    Submodule.span ℂ (Set.range fun p : ToricCodeGroup × ToricCodeGroup ↦
      checkerboardState w h (toricCodeTorusState p.1 p.2)) = checkerboardGroundSpace w h := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (checkerboardGroundSpace_le_span_toricCodeFluxState.trans (Submodule.span_le.mpr ?_))
  · rintro _ ⟨p, rfl⟩
    exact checkerboardState_toricCodeTorusState_mem p.1 p.2
  · rintro _ ⟨q, rfl⟩
    exact checkerboardState_toricCodeFluxState_mem_span q

variable (w h) in
/-- **The basis of TNLean's closures**: the transports of the four closures
`toricCodeTorusState a b` of TNLean's primal tensor form a basis of the ground space. -/
def checkerboardGroundBasis :
    Module.Basis (ToricCodeGroup × ToricCodeGroup) ℂ (checkerboardGroundSpace w h) :=
  .mk (v := fun p ↦ ⟨_, checkerboardState_toricCodeTorusState_mem p.1 p.2⟩)
    (LinearIndependent.of_comp (checkerboardGroundSpace w h).subtype
      linearIndependent_checkerboardState_toricCodeTorusState) (by
    refine (Submodule.map_injective_of_injective
      (checkerboardGroundSpace w h).injective_subtype ?_).ge
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    exact span_checkerboardState_toricCodeTorusState)

theorem coe_checkerboardGroundBasis (p : ToricCodeGroup × ToricCodeGroup) :
    (checkerboardGroundBasis w h p : 𝓢) = checkerboardState w h (toricCodeTorusState p.1 p.2) := by
  rw [checkerboardGroundBasis, Module.Basis.mk_apply]

/-! ### The gauge average of the trivial configuration -/

private theorem units_eq_of_mul_eq_one : ∀ a b : ℤˣ, a * b = 1 → a = b := by
  decide

private theorem units_eq_neg_of_mul_eq_neg_one : ∀ a b : ℤˣ, a * b = -1 → a = -b := by
  decide

private theorem units_ne_neg : ∀ a : ℤˣ, a ≠ -a := by
  decide

private theorem units_neg_gauge : ∀ a b : ℤˣ, -a * 1 * (-b)⁻¹ = a * 1 * b⁻¹ := by
  decide

/-- **The checkerboard torus is connected**: a gauge transformation that fixes the trivial
configuration is constant. -/
theorem checkerboard_eq_of_gaugeAct_one_eq_one (m : TorusVertex w h × Bool → ℤˣ)
    (hm : GroupElement.gaugeAct (Λ := checkerboardTorus w h) m 1 = 1) (p : TorusVertex w h × Bool) :
    m p = m (0, false) := by
  have he : ∀ v i, m (v, false) = m (v - checkerboardOffset i, true) := fun v i ↦ by
    simpa only [GroupElement.gaugeAct, Pi.one_apply, mul_one, mul_inv_eq_one] using
      congrFun hm (v, i)
  have hw : ∀ v, m (v, true) = m (v, false) := fun v ↦ by
    simpa only [checkerboardOffset, Prod.mk_zero_zero, sub_zero] using (he v 1).symm
  have hx : ∀ x y, m ((x + 1, y), false) = m ((x, y), false) := fun x y ↦ by
    have := he (x + 1, y) 0
    simp only [checkerboardOffset, Prod.mk_sub_mk, add_sub_cancel_right, sub_zero] at this
    rw [this, hw]
  have hy : ∀ x y, m ((x, y + 1), false) = m ((x, y), false) := fun x y ↦ by
    have := he (x, y + 1) 2
    simp only [checkerboardOffset, Prod.mk_sub_mk, add_sub_cancel_right, sub_zero] at this
    rw [this, hw]
  have hb : ∀ v : TorusVertex w h, m (v, false) = m (0, false) := fun ⟨x, y⟩ ↦
    (apply_eq_apply_zero_of_add_one (fun x ↦ m ((x, y), false)) (fun x ↦ hx x y) x).trans
      (apply_eq_apply_zero_of_add_one (fun y ↦ m ((0, y), false)) (fun y ↦ hy 0 y) y)
  obtain ⟨v, _ | _⟩ := p
  · exact hb v
  · rw [hw, hb]

/-- A pure gauge of the checkerboard torus comes from exactly two gauge transformations, `k₀`
and `-k₀`. -/
theorem checkerboard_card_gaugeAct_one_eq (k₀ : TorusVertex w h × Bool → ℤˣ) :
    #{k : TorusVertex w h × Bool → ℤˣ | GroupElement.gaugeAct (Λ := checkerboardTorus w h) k 1 =
      GroupElement.gaugeAct (Λ := checkerboardTorus w h) k₀ 1} = 2 := by
  classical
  have hk₀ : k₀ ≠ -k₀ := fun h ↦ units_ne_neg _ (congrFun h (0, false))
  rw [← card_pair hk₀]
  congr 1
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hk
    have hm : GroupElement.gaugeAct (Λ := checkerboardTorus w h) (k * k₀) 1 = 1 := by
      rw [← GroupElement.gaugeAct_gaugeAct, gaugeAct_eq_mul, hk]
      exact funext fun e ↦ Int.units_mul_self _
    have hc := checkerboard_eq_of_gaugeAct_one_eq_one _ hm
    rcases Int.units_eq_one_or ((k * k₀) (0, false)) with h1 | h1
    · exact Or.inl (funext fun p ↦ units_eq_of_mul_eq_one _ _ ((hc p).trans h1))
    · exact Or.inr (funext fun p ↦ units_eq_neg_of_mul_eq_neg_one _ _ ((hc p).trans h1))
  · rintro (rfl | rfl)
    · rfl
    · exact funext fun e ↦ units_neg_gauge _ _

theorem toricCodeSeamFlux_checkerboardConfig_eq_one_iff (g : TorusVertex w h × Fin 4 → ℤˣ) :
    toricCodeSeamFlux (checkerboardConfig g) = 1 ↔ checkerboardSeam g = 1 := by
  rw [toricCodeSeamFlux_checkerboardConfig, Prod.ext_iff, Prod.ext_iff]
  simp

/-- **The transport of TNLean's flux state of trivial flux is the gauge average of the trivial
configuration**, up to the factor `2`, the number of gauge transformations fixing it. By
`LGT.Z2.configBasis_repr_gaugeSum_one` its coefficients are those of the toric-code state
`LGT.Z2GaugeHiggs.toricCode` of the checkerboard lattice (arXiv:1407.1025v2, lines 259–265). -/
theorem gaugeSum_one_eq_checkerboardState_toricCodeFluxState_one :
    gaugeSum (checkerboardTorus w h) (tensorBasis ℂ (fun _ ↦ ()) 1) =
      (2 : ℂ) • checkerboardState w h (toricCodeFluxState 1) := by
  classical
  refine (configBasis _ _).ext_elem fun p ↦ ?_
  rw [configBasis_repr_gaugeSum, map_smul, Finsupp.smul_apply, configBasis_repr_checkerboardState,
    toricCodeFluxState_apply, smul_eq_mul]
  by_cases hp : IsToricCodeBondCompatible (checkerboardConfig p.2) ∧
      toricCodeSeamFlux (checkerboardConfig p.2) = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), mul_one]
    obtain ⟨k₀, hk₀⟩ := exists_gaugeAct_one_of_checkerboardSeam_eq_one p.2
      ((isToricCodeBondCompatible_checkerboardConfig_iff _).mp hp.1)
      ((toricCodeSeamFlux_checkerboardConfig_eq_one_iff _).mp hp.2)
    rw [hk₀, checkerboard_card_gaugeAct_one_eq]
    norm_num
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), mul_zero, Nat.cast_eq_zero, card_eq_zero,
      filter_eq_empty_iff]
    rintro k - hk
    refine hp ⟨?_, ?_⟩ <;> rw [← hk]
    · rw [isToricCodeBondCompatible_checkerboardConfig_iff, fluxMap_gaugeAct]
      rintro ⟨v, _ | _⟩ <;>
        simp [fluxMap_checkerboardPlaquette_false, fluxMap_checkerboardPlaquette_true]
    · rw [toricCodeSeamFlux_checkerboardConfig_eq_one_iff, checkerboardSeam_gaugeAct]
      simp [checkerboardSeam]

end Dimension

end Z2

end LGT

end
