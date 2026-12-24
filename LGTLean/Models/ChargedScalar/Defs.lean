/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorAdjointPair
import LGTLean.Models.BoseMatter.Defs
import LGTLean.Net.SchriefferWolff.MonomialFamily
import LGTLean.Realization.ChargedScalar

/-!
# Abelian gauge theory with a charged scalar field

On an arbitrary lattice, every link carries a flux in an additive group `F` and every vertex two
bosonic modes, `a` for particles and `b` for antiparticles, with unbounded occupations
(`LGT.ChargedScalar.matter`). The matter field is `φ = a + b†`, and the Hamiltonian is

`H = Σ_e f_e(E_e) + Σ_v W_v(n^a_v, n^b_v) + Σ_v r_v (a†_v b†_v + b_v a_v)
  + Σ_p (β_p W_p + h.c.) + Σ_e (t_e φ†_{src e} U_e φ_{dst e} + h.c.)`

with arbitrary on-site energies `W_v` of the two occupations and real `r_v`. A mass term
`M φ†_v φ_v` is the case `W_v(m, n) = M (m + n + 1)`, `r_v = M`
(`LGT.ChargedScalar.phiDag_mul_phi`).

The hopping term of a link has eight monomials: the hop of a particle or of an antiparticle in the
two directions, and the creation and the annihilation of a pair at the ends of the link, for the two
orientations of the flux. The electric energy, the hopping terms and the pair terms are unbounded.

Source: Chanda, Zakrzewski, Lewenstein and Tagliacozzo, arXiv:1909.12657v3, `supple_bsm_jz.tex`,
`eq:Hamil3` (lines 69–74): `f(l) = l²`, `W(m, n) = ((m/q)² + 3 x) (m + n + 1)`, `r = (m/q)² + x` and
`t = -x` on a chain, without magnetic terms; `eq:Hamil4` (lines 83–88), after a Bogoliubov
transformation, has `r = 0`. The variable `U_e` here raises the flux, and is `U†_j` of the source,
for the link from `j` to `j + 1`. The general lattice, the magnetic terms and the general on-site
energies are not in this source.

The Hamiltonian is essentially self-adjoint for all energies and couplings, see
`LGTLean/Models/ChargedScalar/SelfAdjoint.lean`. The relative bounds are in
`LGTLean/Models/ChargedScalar/Bounds.lean`, the domain of the closure for small couplings in
`LGTLean/Models/ChargedScalar/StrongCoupling.lean` and the ground state in
`LGTLean/Models/ChargedScalar/GroundState.lean`. The Bogoliubov transformation that removes the pair
terms is in `LGTLean/Models/ChargedScalar/Bogoliubov.lean`. The theory with quartic terms
`λ_v (φ†_v φ_v)²` is in `LGTLean/Models/ChargedScalar/Quartic.lean`. For one bosonic mode at
every vertex see `LGTLean/Models/BoseMatter/Defs.lean`.

## Main definitions

* `LGT.ChargedScalar.system` — the gauge system.
* `LGT.ChargedScalar.couplings`, `LGT.ChargedScalar.hermitianHamiltonian` — the Kogut–Susskind
  couplings and the Hamiltonian.
* `LGT.ChargedScalar.hopTerm` — the eight monomials of the hopping term of a link.

## Main results

* `LGT.ChargedScalar.commute_gauge_hermitianHamiltonian` — gauge invariance.
* `LGT.ChargedScalar.isAdjointPair_hopTerm` — the monomials of a link are adjoint to each other in
  pairs.
* `LGT.ChargedScalar.hermitianHamiltonian_eq_sum` — the Hamiltonian as a sum of the terms above.
* `LGT.ChargedScalar.hermitianHamiltonian_eq` — the Hamiltonian as a diagonal operator plus terms.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The gauge system: links with flux in `F` and a charged scalar field at every vertex, with
background charges `s`. -/
abbrev system : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End ℂ (F →₀ ℂ))
    (fun _ : V ↦ Module.End ℂ (Fock Bool)) (Module.End ℂ (StateSpace Bool F V E)) :=
  fockSystem χ u hc Λ fun v ↦ matter c (s v)

/-! ### The monomials of the hopping term -/

/-- The end of a link where the term creates the charge that it moves: the source for the term
`φ†_{src e} U_e φ_{dst e}`, for `true`, and the target for its adjoint, for `false`. -/
def headVertex (e : E) : Bool → V
  | true => Λ.src e
  | false => Λ.dst e

/-- The operator of the link: `U_e` for `true`, and its adjoint for `false`. -/
def shift : Bool → Module.End ℂ (F →₀ ℂ)
  | true => raise u
  | false => lower u

/-- The flux after the operator of the link. -/
def step : Bool → F → F
  | true, l => l + u
  | false, l => l - u

theorem isAdjointPair_shift (d : Bool) :
    IsAdjointPair (Finsupp.basisSingleOne (R := ℂ)) (shift u d) (shift u !d) (fun _ ↦ 1)
      (fun _ ↦ 1) (step u d) (step u !d) := by
  cases d <;>
    exact ⟨fun l ↦ by simp [shift, step], fun l ↦ by simp [shift, step],
      fun l _ ↦ by simp [step], fun l _ ↦ by simp [step]⟩

/-- **The monomials of the hopping term of a link**, indexed by the orientation `d`, the term `σ` of
`φ†` and the term `τ` of `φ`. -/
def hopTerm (e : E) (j : Bool × Bool × Bool) : Module.End ℂ (StateSpace Bool F V E) :=
  (system χ u hc Λ s).matterEmb (headVertex Λ e j.1) (create j.2.1) *
    ((system χ u hc Λ s).linkEmb e (shift u j.1) *
      (system χ u hc Λ s).matterEmb (headVertex Λ e !j.1) (destroy j.2.2))

/-- The coefficients of the monomials of a link. -/
def hopAmp (e : E) (j : Bool × Bool × Bool) (q : Config Bool F V E) : ℂ :=
  downAmp j.2.2 (q.1 (headVertex Λ e !j.1)) * upAmp j.2.1 (q.1 (headVertex Λ e j.1))

/-- The configuration after a monomial of a link. -/
def hopCfg (e : E) (j : Bool × Bool × Bool) (q : Config Bool F V E) : Config Bool F V E :=
  (Function.update (Function.update q.1 (headVertex Λ e !j.1)
      (down j.2.2 (q.1 (headVertex Λ e !j.1)))) (headVertex Λ e j.1)
      (up j.2.1 (q.1 (headVertex Λ e j.1))),
    Function.update q.2 e (step u j.1 (q.2 e)))

/-- The index of the adjoint of a monomial: the other orientation, with the two terms of the field
exchanged. -/
def hopAdjoint (j : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!j.1, j.2.2, j.2.1)

theorem hopAdjoint_involutive : Function.Involutive hopAdjoint := fun j ↦ by simp [hopAdjoint]

omit [DecidableEq V] [DecidableEq E] in
theorem headVertex_ne {e : E} (he : Λ.src e ≠ Λ.dst e) (d : Bool) :
    headVertex Λ e d ≠ headVertex Λ e !d := by
  cases d
  · exact he.symm
  · exact he

/-- **The monomials of a link are adjoint to each other in pairs.** -/
theorem isAdjointPair_hopTerm [Finite V] [Finite E] {e : E} (he : Λ.src e ≠ Λ.dst e)
    (j : Bool × Bool × Bool) :
    IsAdjointPair (configBasis Bool F V E) (hopTerm χ u hc Λ s e j)
      (hopTerm χ u hc Λ s e (hopAdjoint j)) (hopAmp Λ e j) (hopAmp Λ e (hopAdjoint j))
      (hopCfg u Λ e j) (hopCfg u Λ e (hopAdjoint j)) := by
  obtain ⟨d, σ, τ⟩ := j
  have hxy := headVertex_ne Λ he d
  have h1 := fun v ρ ↦ GaugeSystem.isAdjointPair_tensor_matterEmb Λ
    (fun _ : E ↦ gaugeLink χ u hc) (fun v ↦ matter c (s v)) v (isAdjointPair_create_destroy ρ)
  have h2 := GaugeSystem.isAdjointPair_tensor_linkEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
    (fun v ↦ matter c (s v)) e (isAdjointPair_shift u d)
  have h3 := (h1 (headVertex Λ e d) σ).mul (h2.mul (h1 (headVertex Λ e !d) τ).symm)
  convert h3 using 1
  · rfl
  · simp only [hopTerm, hopAdjoint, Bool.not_not, mul_assoc]
    rfl
  · funext q
    simp [hopAmp, Function.update_of_ne hxy]
  · funext q
    simp [hopAmp, hopAdjoint, Function.update_of_ne hxy.symm]
  · funext q
    simp [hopCfg, Function.update_of_ne hxy]
  · funext q
    simp [hopCfg, hopAdjoint, Function.update_of_ne hxy.symm]

/-- The hopping term of a link followed forwards or backwards is the sum of four monomials. -/
theorem hopping_eq (e : E) :
    (system χ u hc Λ s).hopping (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) =
        ∑ i : Bool × Bool, hopTerm χ u hc Λ s e (true, i) ∧
      (system χ u hc Λ s).hopping (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) =
        ∑ i : Bool × Bool, hopTerm χ u hc Λ s e (false, i) := by
  have h : ∀ (x y : V) (A : Module.End ℂ (StateSpace Bool F V E)),
      (system χ u hc Λ s).matterEmb x (∑ σ, create σ) *
          (A * (system χ u hc Λ s).matterEmb y (∑ σ, destroy σ)) =
        ∑ i : Bool × Bool, (system χ u hc Λ s).matterEmb x (create i.1) *
          (A * (system χ u hc Λ s).matterEmb y (destroy i.2)) := fun x y A ↦ by
    simp only [map_sum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  constructor
  · refine Eq.trans ?_ (h (Λ.src e) (Λ.dst e) ((system χ u hc Λ s).linkEmb e (raise u)))
    simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
      Matrix.mul_one]
    rfl
  · refine Eq.trans ?_ (h (Λ.dst e) (Λ.src e) ((system χ u hc Λ s).linkEmb e (lower u)))
    simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
      Finset.sum_singleton, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
      Matrix.mul_one]
    rfl

/-! ### The Hamiltonian -/

section Hamiltonian

variable {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ)
  (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ)

/-- The Kogut–Susskind couplings: the closed paths `plaq p` and their reverses with the couplings
`β p` and their conjugates, the electric energy `f e` of the flux on the link `e`, the energy `W v`
of the numbers of particles and antiparticles at the vertex `v` together with the pair term of
amplitude `r v`, and the hopping amplitudes `t e` along the link `e` and their conjugates against
it. -/
def couplings : (system χ u hc Λ s).KogutSusskind (P ⊕ P) (E ⊕ E) where
  electric e := fluxOperator fun l ↦ (f e l : ℂ)
  electric_mem _ := fluxOperator_mem_invariants χ u hc _
  mass v := diagEnd (fun n ↦ (W v (n true) (n false) : ℂ)) + (r v : ℂ) • pair
  mass_mem v := Subalgebra.add_mem _ (diagEnd_mem_invariants c (s v) _)
    (Subalgebra.smul_mem _ (pair_mem_invariants c (s v)) _)
  plaquette := withReverse Λ plaq
  plaquetteCoupling := Sum.elim β fun p ↦ star (β p)
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t fun e ↦ star (t e)

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The Hamiltonian of the theory with a charged scalar field** on the finite combinations of the
product states. -/
def hermitianHamiltonian : Module.End ℂ (StateSpace Bool F V E) :=
  (couplings χ u hc Λ s plaq β f W r t).interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant.** -/
theorem commute_gauge_hermitianHamiltonian (g : V → G) :
    Commute ((system χ u hc Λ s).gauge g : Module.End ℂ (StateSpace Bool F V E))
      (hermitianHamiltonian χ u hc Λ s plaq β f W r t) :=
  (couplings χ u hc Λ s plaq β f W r t).commute_gauge_hamiltonian g

/-- The Hamiltonian as a sum of the electric, on-site, magnetic and hopping terms. -/
theorem hermitianHamiltonian_eq_sum :
    hermitianHamiltonian χ u hc Λ s plaq β f W r t =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)) +
      ∑ v, (system χ u hc Λ s).matterEmb v
        (diagEnd (fun n ↦ (W v (n true) (n false) : ℂ)) + (r v : ℂ) • pair) +
      ∑ p, (β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
        star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse) +
      ∑ e, (t e • ((system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u true) *
            (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, destroy σ))) +
        star (t e) • ((system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u false) *
            (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, destroy σ)))) := by
  have h1 : ∀ e, (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, create σ) *
      ((system χ u hc Λ s).linkEmb e (shift u true) *
        (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, destroy σ)) =
      (system χ u hc Λ s).hopping (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) :=
    fun e ↦ by
      simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
        Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
        Matrix.mul_one]
      rfl
  have h2 : ∀ e, (system χ u hc Λ s).matterEmb (Λ.dst e) (∑ σ, create σ) *
      ((system χ u hc Λ s).linkEmb e (shift u false) *
        (system χ u hc Λ s).matterEmb (Λ.src e) (∑ σ, destroy σ)) =
      (system χ u hc Λ s).hopping (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) :=
    fun e ↦ by
      simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
        Finset.sum_singleton, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
        Matrix.mul_one]
      rfl
  simp only [h1, h2, hermitianHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term]
  simp only [couplings, Sum.elim_inl, Sum.elim_inr, withReverse, Finset.sum_add_distrib]
  abel

/-- The energy `Σ_e f_e(l_e) + Σ_v W_v(n^a_v, n^b_v)` of a configuration. -/
abbrev diagEnergy (q : Config Bool F V E) : ℝ :=
  fockEnergy f (fun v n ↦ W v (n true) (n false)) q

/-- The coupling of the monomials of a link: `t` for one orientation, its conjugate for the
other. -/
def orient (z : ℂ) : Bool → ℂ
  | true => z
  | false => star z

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The hopping terms, the pair terms and the magnetic terms, each with its adjoint. -/
def flowTerms : E ⊕ V ⊕ P → Module.End ℂ (StateSpace Bool F V E)
  | .inl e => ∑ j, orient (t e) j.1 • hopTerm χ u hc Λ s e j
  | .inr (.inl v) => (r v : ℂ) • (system χ u hc Λ s).matterEmb v (cr true * cr false) +
      star (r v : ℂ) • (system χ u hc Λ s).matterEmb v (an false * an true)
  | .inr (.inr p) => β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
      star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse

/-- **The Hamiltonian is a diagonal operator plus the hopping, pair and magnetic terms.** -/
theorem hermitianHamiltonian_eq :
    hermitianHamiltonian χ u hc Λ s plaq β f W r t =
      diagonalEnd (configBasis Bool F V E) (fun q ↦ (diagEnergy f W q : ℂ)) +
        ∑ a, flowTerms χ u hc Λ s plaq β r t a := by
  rw [show diagEnergy f W = fockEnergy f fun v n ↦ W v (n true) (n false) from rfl,
    ← sum_linkEmb_add_sum_matterEmb χ u hc Λ fun v ↦ matter c (s v)]
  have h1 : ∀ e, flowTerms χ u hc Λ s plaq β r t (.inl e) =
      t e • (system χ u hc Λ s).hopping
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
        star (t e) • (system χ u hc Λ s).hopping
          (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) := fun e ↦ by
    rw [(hopping_eq χ u hc Λ s e).1, (hopping_eq χ u hc Λ s e).2, flowTerms,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.smul_sum, Finset.smul_sum]
    rfl
  have h2 : ∀ v, flowTerms χ u hc Λ s plaq β r t (.inr (.inl v)) =
      (r v : ℂ) • (system χ u hc Λ s).matterEmb v pair := fun v ↦ by
    rw [flowTerms, pair, map_add, smul_add, Complex.star_def, Complex.conj_ofReal]
  simp only [hermitianHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term,
    h1, h2]
  simp only [couplings, Sum.elim_inl, Sum.elim_inr, withReverse, flowTerms,
    Finset.sum_add_distrib, map_add, map_smul]
  abel

end Hamiltonian

end ChargedScalar

end LGT

end
