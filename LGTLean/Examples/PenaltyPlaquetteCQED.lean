/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltyPlaquetteRotor
import LGTLean.Examples.SumGaussLaw
import LGTLean.Gauge.Lattices.SquareRectangle
import LGTLean.Models.FluxMatter.GaussCharge
import LGTLean.Realization.AbelianFluxStagger

/-!
# Plaquettes from a Gauss-law penalty: the canonical transformation to compact QED

In the bosonic proposal of `LGT.PenaltyPlaquette` the scattering lengths of the atoms produce
the *sum* Gauss law `G_{m,n} = δ¹_{m,n} + δ²_{m,n} + δ¹_{m-1,n} + δ²_{m,n-1} - Δ_{m,n}`
(`eq:modgauss`), all incident links with the same sign, and the products of two hops are the
plaquettes `U₁ U₂† U₃ U₄†` in the variables of the atoms (`LGT.PenaltyPlaquette.rotorHop`,
`LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single`). The "right" degrees of freedom of
compact QED are obtained by the canonical transformation

  `E^k_{m,n} = (-1)^{m+n} δ^k_{m,n}`, `θ^k_{m,n} ↦ (-1)^{m+n} θ^k_{m,n}`,
  `q_{m,n} = (-1)^{m+n} Δ_{m,n}` (`eq:cantrans`).

On the flux basis `(E → ℤ) →₀ ℂ` of `LGT.AbelianFlux` (the excesses `δ` of the rotor limit) it is
the relabelling `LGT.AbelianFlux.stagger` with the sign `σ(src e)` of the vertex a link leaves,
for a sign `σ : V → ℤˣ` that changes along every link (a proper two-colouring; `(-1)^{m+n}` on
the square lattice). Conjugation by it

* sends the sum Gauss generator at `v` to `σ(v)` times the divergence Gauss generator
  `div E - q` with `q = σ Δ` (`LGT.SumGaussLaw.divGauss`, which is
  `LGT.FluxMatter.gaussCharge` with background charge `-q` and no matter), so the
  gauge-invariant subspaces correspond and the penalty `λ Σ_v G_v²` of `eq:HG` becomes
  `λ Σ_v (div E - q)_v²`;
* fixes the electric energy `Σ_e δ_e²`, which becomes `Σ_e E_e²`;
* sends each link operator `U_e` to `U_e` or `U_e†` according to `σ(src e)`, and the plaquette
  `U₁ U₂† U₃ U₄†` of the atoms around a unit square of the square lattice to the Kogut–Susskind
  plaquette `U₁ U₂ U₃† U₄†` of the library (`LGT.rectanglePlaquette`, the flux shift by its
  flow) when the lower left corner is even, and to its inverse, the reversed plaquette, when it
  is odd.

The sum Gauss operator in the flux variables is the pullback of the atomic Gauss operator
`LGT.PenaltyPlaquette.gauss` along the excess `δ = n - N₀`, with `N₀` times the number of link
ends at `v` absorbed into `Δ`, as in the source; being diagonal, the pullback is exact.

The theorems hold on every lattice with a proper two-colouring; the plaquettes are stated on the
square lattice of the rectangle with open boundaries (`LGT.squareRectangle`), the finite lattice
of the figure. The square torus `L × L` admits the colouring `(-1)^{m+n}` only for even `L`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, `eq:modgauss` (line 1844), `eq:cantrans`
(line 1850, context lines 1840–1856), `eq:HG` (lines 1749–1760) and the figure
`fig:Generation-of-plaquette` (lines 1815–1834), whose arrows are "to the language of the
simulating systems (atoms) and not to the 'right signs' of cQED, obtained after the canonical
transformation".

## Main definitions

* `LGT.PenaltyPlaquette.sumGaussFlux`, `LGT.PenaltyPlaquette.divGaussFlux` — the sum and the
  divergence Gauss generators on the flux basis.
* `LGT.PenaltyPlaquette.rectangleSign` — the colouring `(-1)^{m+n}` of the rectangle.

## Main results

* `LGT.PenaltyPlaquette.fluxPullback_sumGaussFlux` — the atomic Gauss operator in the flux
  variables.
* `LGT.PenaltyPlaquette.conj_stagger_sumGaussFlux` — the sum Gauss law becomes `σ (div E - q)`.
* `LGT.PenaltyPlaquette.isGaugeInvariant_stagger_iff` — the gauge-invariant subspaces correspond.
* `LGT.PenaltyPlaquette.conj_stagger_penalty` — the penalty becomes the compact-QED penalty.
* `LGT.PenaltyPlaquette.conj_stagger_electric` — the electric energy is unchanged.
* `LGT.PenaltyPlaquette.conj_stagger_rotorPlaquette` — the atomic plaquette of four links around
  a face becomes `σ` times its flow.
* `LGT.PenaltyPlaquette.conj_stagger_rotorPlaquette_rectangle`,
  `LGT.PenaltyPlaquette.raise_flow_rectanglePlaquette` — on the square lattice, the plaquette of
  compact QED `U₁ U₂ U₃† U₄†`, or its inverse.
-/

noncomputable section

namespace LGT

namespace PenaltyPlaquette

open AbelianFlux SumGaussLaw

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-! ### The Gauss law -/

/-- **The sum Gauss generator on the flux basis**: the diagonal operator of
`l ↦ Σ_{e ∋ v} l_e - Δ_v`, every link at `v` counted once at each of its ends. Source:
arXiv:1503.02312, `eq:modgauss` (line 1844). -/
def sumGaussFlux (Δ : V → ℤ) (v : V) : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  diagEnd fun l ↦ (sumGauss Λ l Δ v : ℂ)

/-- **The divergence Gauss generator on the flux basis**: the diagonal operator of
`l ↦ (div l)_v - q_v`, the flux leaving `v` minus the flux entering it, minus the static charge.
It is the Gauss law of compact QED, `LGT.FluxMatter.gaussCharge` with background `-q` and no
matter (`LGT.PenaltyPlaquette.divGauss_eq_gaussCharge`). -/
def divGaussFlux (q : V → ℤ) (v : V) : Module.End ℂ ((E → ℤ) →₀ ℂ) :=
  diagEnd fun l ↦ (divGauss Λ l q v : ℂ)

/-- The divergence Gauss law with static charges `q` is the Gauss charge of
`LGT.FluxMatter.gaussCharge` with background charge `-q`: the Gauss law `G(v) = n(v)` of
arXiv:1905.00652v2, `Gdef`, `GaussG`, with no matter. -/
theorem divGauss_eq_gaussCharge (l : E → ℤ) (q : V → ℤ) (v : V) :
    divGauss Λ l q v = FluxMatter.gaussCharge Λ (-q) l v := by
  simp only [divGauss, FluxMatter.gaussCharge, Pi.neg_apply]
  ring

omit [DecidableEq V] [Fintype E] in
/-- A diagonal operator of the flux basis read on the atoms is the diagonal operator of the
excesses: no truncation at zero atoms occurs. -/
theorem fluxPullback_diagEnd (N₀ : ℕ) (f : (E → ℤ) → ℂ) :
    fluxPullback N₀ (diagEnd f) = diagEnd (f ∘ excess N₀) :=
  Finsupp.lhom_ext fun n c ↦ by
    rw [fluxPullback_apply, Finsupp.mapDomain_single, diagEnd_single, Finsupp.comapDomain_single,
      diagEnd_single, Function.comp_apply]

/-- **The atomic Gauss operator in the flux variables**: the sum Gauss operator
`LGT.PenaltyPlaquette.gauss` of the atoms, with `Δ_v + N₀ Σ_e inc(v, e)` in place of `Δ_v`, is
the sum Gauss generator of the excesses `δ = n - N₀`. Source: arXiv:1503.02312, lines 1776–1784
(`N = N₀ + δ`) and `eq:modgauss`. -/
theorem fluxPullback_sumGaussFlux (N₀ : ℕ) (Δ : V → ℤ) (v : V) :
    fluxPullback N₀ (sumGaussFlux Λ Δ v) =
      gauss Λ (fun w ↦ (Δ w : ℂ) + N₀ * ∑ e, inc Λ w e) v := by
  rw [sumGaussFlux, fluxPullback_diagEnd, gauss]
  congr 1
  funext n
  have h : ∀ e, inc Λ v e * (n e : ℂ) = (if Λ.src e = v then ((n e : ℂ) - N₀) else 0) +
      (if Λ.dst e = v then ((n e : ℂ) - N₀) else 0) + N₀ * inc Λ v e := by
    intro e
    simp only [inc]
    split_ifs <;> ring
  simp only [Function.comp_apply, sumGauss, excess]
  push_cast
  rw [Finset.sum_congr rfl fun e _ ↦ h e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

variable {Λ} {σ : V → ℤˣ}

/-- A sign `±1`, read as a complex number, squares to one. -/
theorem units_coe_mul_coe_complex (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- **The canonical transformation of the Gauss law**: on a lattice with a sign `σ` changing
along every link, conjugation by the relabelling `δ ↦ σ(src e) δ` of the flux basis sends the sum
Gauss generator at `v` to `σ(v)` times the divergence Gauss generator with charges `q = σ Δ`.
Source: arXiv:1503.02312, `eq:modgauss` and `eq:cantrans` (lines 1844–1850). -/
theorem conj_stagger_sumGaussFlux (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) (Δ : V → ℤ) (v : V) :
    (stagger ℂ (σ ∘ Λ.src)).conjAlgEquiv ℂ (sumGaussFlux Λ Δ v) =
      ((σ v : ℤ) : ℂ) • divGaussFlux Λ (fun w ↦ (σ w : ℤ) * Δ w) v := by
  rw [sumGaussFlux, conj_stagger_diagEnd, divGaussFlux, ← diagEnd_const_mul]
  congr 1
  funext l
  have hl : (fun e ↦ (σ (Λ.src e) : ℤ) * staggerFlux (σ ∘ Λ.src) l e) = l := funext fun e ↦ by
    simp only [staggerFlux_apply, Function.comp_apply, smul_eq_mul, ← mul_assoc,
      Int.units_coe_mul_self, one_mul]
  rw [Function.comp_apply, sumGauss_eq (σ := fun w ↦ (σ w : ℤ))
    (fun w ↦ Int.units_coe_mul_self (σ w)) (fun e ↦ by rw [hσ e, Units.val_neg]), hl]
  push_cast
  rfl

/-- The divergence Gauss generator on a relabelled state: `(div E - q)_v` applied to the state
in the variables `E = σ δ` is `σ(v)` times the relabelled sum Gauss generator. -/
theorem divGaussFlux_stagger (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) (Δ : V → ℤ) (v : V)
    (ψ : (E → ℤ) →₀ ℂ) :
    divGaussFlux Λ (fun w ↦ (σ w : ℤ) * Δ w) v (stagger ℂ (σ ∘ Λ.src) ψ) =
      ((σ v : ℤ) : ℂ) • stagger ℂ (σ ∘ Λ.src) (sumGaussFlux Λ Δ v ψ) := by
  have h := LinearMap.congr_fun (conj_stagger_sumGaussFlux hσ Δ v) (stagger ℂ (σ ∘ Λ.src) ψ)
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, stagger_symm, stagger_stagger,
    LinearMap.smul_apply] at h
  rw [h, smul_smul, units_coe_mul_coe_complex, one_smul]

/-- **The gauge-invariant subspaces correspond**: a state satisfies the sum Gauss law of the
atoms with offsets `Δ` exactly when its relabelling satisfies the Gauss law `div E = q` of
compact QED with charges `q = σ Δ`. Source: arXiv:1503.02312, `eq:cantrans`. -/
theorem isGaugeInvariant_stagger_iff (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) (Δ : V → ℤ)
    (ψ : (E → ℤ) →₀ ℂ) :
    GaussPenalty.IsGaugeInvariant (divGaussFlux Λ fun w ↦ (σ w : ℤ) * Δ w)
        (stagger ℂ (σ ∘ Λ.src) ψ) ↔
      GaussPenalty.IsGaugeInvariant (sumGaussFlux Λ Δ) ψ := by
  refine forall_congr' fun v ↦ ?_
  rw [divGaussFlux_stagger hσ, smul_eq_zero, LinearEquiv.map_eq_zero_iff]
  have : ((σ v : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  simp [this]

/-- **The penalty becomes the compact-QED penalty**: `λ Σ_v G_v²` of `eq:HG` with the sum Gauss
law is conjugate to `λ Σ_v (div E - q)_v²` with `q = σ Δ`. Source: arXiv:1503.02312, `eq:HG`
(line 1750) and `eq:cantrans`. -/
theorem conj_stagger_penalty [Fintype V] (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) (Δ : V → ℤ)
    (lam : ℂ) :
    (stagger ℂ (σ ∘ Λ.src)).conjAlgEquiv ℂ (GaussPenalty.penalty (sumGaussFlux Λ Δ) lam) =
      GaussPenalty.penalty (divGaussFlux Λ fun w ↦ (σ w : ℤ) * Δ w) lam := by
  simp only [GaussPenalty.penalty, map_smul, map_sum, map_mul, conj_stagger_sumGaussFlux hσ,
    smul_mul_smul_comm, units_coe_mul_coe_complex, one_smul]

/-! ### The electric energy and the link operators -/

/-- **The electric energy is unchanged**: `Σ_e δ_e²` is `Σ_e E_e²` for any signs on the links.
Source: arXiv:1503.02312, `eq:cantrans`. -/
theorem conj_stagger_electric (s : E → ℤˣ) :
    (stagger ℂ s).conjAlgEquiv ℂ (diagEnd fun l : E → ℤ ↦ ∑ e, ((l e : ℤ) : ℂ) ^ 2) =
      diagEnd fun l : E → ℤ ↦ ∑ e, ((l e : ℤ) : ℂ) ^ 2 :=
  conj_stagger_diagEnd_sum_of_even s (fun _ x ↦ ((x : ℤ) : ℂ) ^ 2) fun _ x ↦ by
    push_cast
    ring

variable [DecidableEq E]

omit [DecidableEq V] [Fintype E] in
/-- **The atomic plaquette after the canonical transformation**: for links `e₁, e₂` meeting at
`dst e₁ = src e₂` and `e₃, e₄` meeting at `dst e₄ = src e₃`, with `src e₄ = src e₁`, the product
`U₁ U₂† U₃ U₄†` of two rotor hops (`LGT.PenaltyPlaquette.rotorHop_mul_rotorHop_single`) is
conjugate to the shift of the fluxes by `σ(src e₁) (e₁ + e₂ - e₃ - e₄)`. Source:
arXiv:1503.02312, `fig:Generation-of-plaquette` (lines 1815–1834) and `eq:cantrans`. -/
theorem conj_stagger_rotorPlaquette (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e)) {e₁ e₂ e₃ e₄ : E}
    (h₁₂ : Λ.src e₂ = Λ.dst e₁) (h₄₃ : Λ.src e₃ = Λ.dst e₄) (h₁₄ : Λ.src e₄ = Λ.src e₁) :
    (stagger ℂ (σ ∘ Λ.src)).conjAlgEquiv ℂ
        (raise (Pi.single e₁ (1 : ℤ)) * lower (Pi.single e₂ 1) *
          (raise (Pi.single e₃ 1) * lower (Pi.single e₄ 1))) =
      raise ((σ (Λ.src e₁) : ℤ) • (Pi.single e₁ 1 + Pi.single e₂ 1 - Pi.single e₃ 1 -
        Pi.single e₄ 1)) := by
  simp only [lower_eq_raise_neg, raise_mul_raise, conj_stagger_raise, map_add, map_neg,
    staggerFlux_single, Function.comp_apply, h₁₂, h₄₃, h₁₄, hσ, Units.val_neg]
  simp only [Pi.single_smul']
  congr 1
  module

/-- The colouring `(-1)^{m+n}` of the vertices of the rectangle. Source: arXiv:1503.02312,
`eq:cantrans` (line 1850). -/
def rectangleSign {m n : ℕ} (v : Fin (m + 1) × Fin (n + 1)) : ℤˣ :=
  (-1) ^ ((v.1 : ℕ) + (v.2 : ℕ))

/-- The colouring of the rectangle changes along every link. -/
theorem rectangleSign_dst {m n : ℕ} (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    rectangleSign ((squareRectangle m n).dst e) = -rectangleSign ((squareRectangle m n).src e) := by
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · simp only [rectangleSign, Fin.val_succ, Fin.val_castSucc, add_right_comm _ 1, pow_succ,
      mul_neg_one]
  · simp only [rectangleSign, Fin.val_succ, Fin.val_castSucc, ← add_assoc, pow_succ,
      mul_neg_one]

/-- **The plaquette of compact QED as a flux shift**: the shift of the fluxes by the flow of a
plaquette of the rectangle is `U₁ U₂ U₃† U₄†`, the plaquette of arXiv:1409.3085v2, `mag`
(lines 387–390), with the links in the order of `LGT.holonomy_rectanglePlaquette`. -/
theorem raise_flow_rectanglePlaquette {m n : ℕ} (p : Fin m × Fin n) :
    raise (𝕜 := ℂ) (rectanglePlaquette p).flow =
      raise (Pi.single (Sum.inl (p.1, p.2.castSucc)) 1) *
        raise (Pi.single (Sum.inr (p.1.succ, p.2)) 1) *
        lower (Pi.single (Sum.inl (p.1, p.2.succ)) 1) *
        lower (Pi.single (Sum.inr (p.1.castSucc, p.2)) 1) := by
  simp only [lower_eq_raise_neg, raise_mul_raise, rectanglePlaquette, Lattice.Path.flow]
  congr 1
  abel

/-- **The canonical transformation of the plaquettes on the square lattice**: around the unit
square with lower left corner `c`, the atomic plaquette `U₁ U₂† U₃ U₄†` of the two rotor hops
across the corners `(i + 1, j)` and `(i, j + 1)` is conjugate to the shift of the fluxes by
`(-1)^c` times the flow of the plaquette: the plaquette `U₁ U₂ U₃† U₄†` of compact QED when `c`
is even (`LGT.PenaltyPlaquette.raise_flow_rectanglePlaquette`), its inverse when `c` is odd.
Source: arXiv:1503.02312, `fig:Generation-of-plaquette` (lines 1815–1834) and `eq:cantrans`
(line 1850). -/
theorem conj_stagger_rotorPlaquette_rectangle {m n : ℕ} (p : Fin m × Fin n) :
    (stagger ℂ (rectangleSign ∘ (squareRectangle m n).src)).conjAlgEquiv ℂ
        (raise (Pi.single (Sum.inl (p.1, p.2.castSucc)) (1 : ℤ)) *
            lower (Pi.single (Sum.inr (p.1.succ, p.2)) 1) *
          (raise (Pi.single (Sum.inl (p.1, p.2.succ)) 1) *
            lower (Pi.single (Sum.inr (p.1.castSucc, p.2)) 1))) =
      raise ((rectangleSign (p.1.castSucc, p.2.castSucc) : ℤ) • (rectanglePlaquette p).flow) := by
  rw [conj_stagger_rotorPlaquette (e₁ := Sum.inl (p.1, p.2.castSucc))
    (e₂ := Sum.inr (p.1.succ, p.2)) (e₃ := Sum.inl (p.1, p.2.succ))
    (e₄ := Sum.inr (p.1.castSucc, p.2)) rectangleSign_dst rfl rfl rfl]
  congr 2
  simp only [rectanglePlaquette, Lattice.Path.flow]
  abel

/-- **The canonical transformation of the Gauss law on the square lattice**: with the colouring
`(-1)^{m+n}`, the sum Gauss law of the atoms holds exactly when the relabelled state satisfies
`div E = q` with `q = (-1)^{m+n} Δ`. Source: arXiv:1503.02312, `eq:modgauss` and `eq:cantrans`
(lines 1844–1850). -/
theorem isGaugeInvariant_stagger_rectangle_iff {m n : ℕ} (Δ : Fin (m + 1) × Fin (n + 1) → ℤ)
    (ψ : (((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) → ℤ) →₀ ℂ) :
    GaussPenalty.IsGaugeInvariant
        (divGaussFlux (squareRectangle m n) fun w ↦ (rectangleSign w : ℤ) * Δ w)
        (stagger ℂ (rectangleSign ∘ (squareRectangle m n).src) ψ) ↔
      GaussPenalty.IsGaugeInvariant (sumGaussFlux (squareRectangle m n) Δ) ψ :=
  isGaugeInvariant_stagger_iff rectangleSign_dst Δ ψ

end PenaltyPlaquette

end LGT

end
