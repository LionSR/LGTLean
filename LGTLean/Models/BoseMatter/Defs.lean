/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.TensorSystem
import LGTLean.Models.PureFlux.Defs
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.Leakage.Monomial
import LGTLean.Realization.BosonMatter

/-!
# Abelian gauge theory with bosonic matter

On an arbitrary lattice, every link carries a flux in an additive group `F` and every vertex a
bosonic mode with an unbounded occupation. The states, the Wilson lines and the diagonal energies
are treated for any set `ι` of bosonic modes at every vertex, with any action of the gauge group on
them (`LGT.BoseMatter.fockSystem`); two modes give a charged scalar field with particles and
antiparticles, see `LGTLean/Models/ChargedScalar/Defs.lean`.

For one mode, the gauge group acts through a character `c`: the flux `l` carries the character
`χ_l`, the link variable raises the flux by `u` with `χ_u = c`, and `n` bosons at the vertex `v`
have charge `n - s v`, for background charges `s` (`LGT.BosonMatter.matter`).

The Hamiltonian is

`H = Σ_e f_e(E_e) + Σ_v W_v(n_v) + Σ_p (β_p W_p + h.c.) + Σ_e (t_e a†_{src e} U_e a_{dst e} + h.c.)`

with an arbitrary on-site energy `W_v` of the occupation, for instance a mass term `m n`, a
repulsion `U n²`, or a combination of the two. A hop moves a boson across a link, changes the flux
on it by `u`, and has the amplitude `√(n_y (n_x + 1))`, for a boson that moves from `y` to `x`: both
the electric energy and the hopping terms are unbounded.

The Hilbert space and the perturbation theory are in
`LGTLean/Models/BoseMatter/StrongCoupling.lean`. For at most one boson at every vertex see
`LGTLean/Models/FluxMatter/Defs.lean`.

## Main definitions

* `LGT.BoseMatter.fockSystem` — the gauge system for any bosonic modes at the vertices.
* `LGT.BoseMatter.system` — the gauge system with one mode at every vertex.
* `LGT.BoseMatter.couplings`, `LGT.BoseMatter.hermitianHamiltonian` — the Kogut–Susskind couplings
  and the Hamiltonian.

## Main results

* `LGT.BoseMatter.commute_gauge_hermitianHamiltonian` — gauge invariance.
* `LGT.BoseMatter.isAdjointPair_hopping` — the two hopping terms of a link are adjoint monomial
  operators with the amplitudes `√(n_y (n_x + 1))`.
* `LGT.BoseMatter.hermitianHamiltonian_eq` — the Hamiltonian as a diagonal operator plus terms.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace BoseMatter

open AbelianFlux Boson PureFlux

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ) {ι : Type*}

/-- The state space: the bosonic modes `ι` at every vertex and a flux in `F` for every link. -/
abbrev StateSpace (ι F V E : Type*) : Type _ :=
  (⨂[ℂ] _ : V, Fock ι) ⊗[ℂ] (⨂[ℂ] _ : E, (F →₀ ℂ))

/-- The configurations: an occupation of every mode at every vertex and a flux on every link. -/
abbrev Config (ι F V E : Type*) : Type _ := (V → ι → ℕ) × (E → F)

/-- The basis of product states of definite occupations and fluxes. -/
abbrev configBasis (ι F V E : Type*) [Finite V] [Finite E] :
    Module.Basis (Config ι F V E) ℂ (StateSpace ι F V E) :=
  tensorBasisBasis ℂ (fun _ : V ↦ ι → ℕ) fun _ : E ↦ F

section System

variable (m : V → Matter (charRep c) (Module.End ℂ (Fock ι)))

/-- The gauge system with links of flux in `F` and any matter `m v` made of the bosonic modes `ι` at
the vertex `v`, both for the character `c`. -/
def fockSystem : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End ℂ (F →₀ ℂ))
    (fun _ : V ↦ Module.End ℂ (Fock ι)) (Module.End ℂ (StateSpace ι F V E)) :=
  GaugeSystem.tensor (ML := fun _ ↦ F →₀ ℂ) (MM := fun _ ↦ Fock ι) Λ
    (fun _ ↦ gaugeLink χ u hc) m

/-! ### The action on product basis states -/

theorem linkEmb_tensorBasis (e : E) (K : Module.End ℂ (F →₀ ℂ)) (n : V → ι → ℕ) (l : E → F)
    (y : F) (a : ℂ) (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (fockSystem χ u hc Λ m).linkEmb e K (tensorBasis ℂ n l) =
      a • tensorBasis ℂ n (Function.update l e y) :=
  GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : E ↦ F) (XM := fun _ : V ↦ ι → ℕ)
    _ _ _ e K n l y a hK

theorem matterEmb_tensorBasis (v : V) (K : Module.End ℂ (Fock ι)) (n : V → ι → ℕ)
    (l : E → F) (n' : ι → ℕ) (a : ℂ) (hK : K (Finsupp.single (n v) 1) = Finsupp.single n' a) :
    (fockSystem χ u hc Λ m).matterEmb v K (tensorBasis ℂ n l) =
      a • tensorBasis ℂ (Function.update n v n') l :=
  GaugeSystem.tensor_matterEmb_tensorBasis (XL := fun _ : E ↦ F) (XM := fun _ : V ↦ ι → ℕ)
    _ _ _ v K n l n' a hK

theorem fluxOperator_tensorBasis (e : E) (f : F → ℂ) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).linkEmb e (fluxOperator f) (tensorBasis ℂ n l) =
      f (l e) • tensorBasis ℂ n l := by
  have h := linkEmb_tensorBasis χ u hc Λ m e (fluxOperator f) n l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

theorem diagEnd_tensorBasis (v : V) (f : (ι → ℕ) → ℂ) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).matterEmb v (diagEnd f) (tensorBasis ℂ n l) =
      f (n v) • tensorBasis ℂ n l := by
  have h := matterEmb_tensorBasis χ u hc Λ m v (diagEnd f) n l (n v) (f (n v))
    (by rw [diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

variable [DecidableEq ι] in
theorem an_tensorBasis (v : V) (i : ι) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).matterEmb v (an i) (tensorBasis ℂ n l) =
      Boson.sq (n v i) • tensorBasis ℂ (Function.update n v (n v - e i)) l :=
  matterEmb_tensorBasis χ u hc Λ m v _ n l _ _ (by rw [an_single, mul_one])

variable [DecidableEq ι] in
theorem cr_tensorBasis (v : V) (i : ι) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).matterEmb v (cr i) (tensorBasis ℂ n l) =
      Boson.sq (n v i + 1) • tensorBasis ℂ (Function.update n v (n v + e i)) l :=
  matterEmb_tensorBasis χ u hc Λ m v _ n l _ _ (by rw [cr_single, mul_one])

theorem raise_tensorBasis (e : E) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).linkEmb e (raise u) (tensorBasis ℂ n l) =
      tensorBasis ℂ n (Function.update l e (l e + u)) := by
  rw [linkEmb_tensorBasis χ u hc Λ m e _ n l (l e + u) 1 (raise_single _ _ _), one_smul]

theorem lower_tensorBasis (e : E) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).linkEmb e (lower u) (tensorBasis ℂ n l) =
      tensorBasis ℂ n (Function.update l e (l e - u)) := by
  rw [linkEmb_tensorBasis χ u hc Λ m e _ n l (l e - u) 1 (lower_single _ _ _), one_smul]

/-! ### Wilson loops -/

/-- The Wilson line of a path shifts the flux on every link by `u` times the flow of the path
through it, and leaves the matter unchanged. -/
theorem wilsonLine_tensorBasis : ∀ {x y : V} (p : Λ.Path x y) (n : V → ι → ℕ) (l : E → F),
    (fockSystem χ u hc Λ m).wilsonLine p () () (tensorBasis ℂ n l) =
      tensorBasis ℂ n (fun e ↦ l e + p.flow e • u)
  | _, _, .nil _, n, l => by
    simp [Lattice.Path.flow]
  | _, _, .forward e p, n, l => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      show (fockSystem χ u hc Λ m).U e () default =
        (fockSystem χ u hc Λ m).linkEmb e (raise u) from rfl,
      mul_apply_eq_comp, wilsonLine_tensorBasis p, raise_tensorBasis]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Lattice.Path.flow, add_smul, add_assoc, add_comm u]
    · simp [Lattice.Path.flow, he]
  | _, _, .backward e p, n, l => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton,
      show (fockSystem χ u hc Λ m).Urev e () default =
        (fockSystem χ u hc Λ m).linkEmb e (lower u) from rfl,
      mul_apply_eq_comp, wilsonLine_tensorBasis p, lower_tensorBasis]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Lattice.Path.flow, add_smul, sub_eq_add_neg, add_assoc, add_comm (-u)]
    · simp [Lattice.Path.flow, he]

/-- A Wilson loop shifts the flux on every link by `u` times the flow of the loop through it. -/
theorem wilsonLoop_tensorBasis {x : V} (p : Λ.Path x x) (n : V → ι → ℕ) (l : E → F) :
    (fockSystem χ u hc Λ m).wilsonLoop p (tensorBasis ℂ n l) =
      tensorBasis ℂ n (fun e ↦ l e + p.flow e • u) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, wilsonLine_tensorBasis]

/-- A Wilson loop and its reverse are adjoint shifts of the fluxes. -/
theorem isAdjointPair_wilsonLoop [Finite V] [Finite E] {x : V} (p : Λ.Path x x) :
    IsAdjointPair (configBasis ι F V E) ((fockSystem χ u hc Λ m).wilsonLoop p)
      ((fockSystem χ u hc Λ m).wilsonLoop p.reverse) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun q ↦ (q.1, fun e ↦ q.2 e + p.flow e • u))
      (fun q ↦ (q.1, fun e ↦ q.2 e - p.flow e • u)) where
  left q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply, wilsonLoop_tensorBasis, one_smul]
  right q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply, wilsonLoop_tensorBasis, one_smul]
    congr 1
    funext e
    simp only [Lattice.Path.flow_reverse, Pi.neg_apply, neg_smul, sub_eq_add_neg]
  left_inv q _ := ⟨by simp, by simp⟩
  right_inv q _ := ⟨by simp, by simp⟩

/-- The energy `Σ_e f_e(l_e) + Σ_v w_v(n_v)` of a configuration, for on-site energies `w_v` that are
functions of all occupations of the vertex. -/
def fockEnergy [Fintype V] [Fintype E] (f : E → F → ℝ) (w : V → (ι → ℕ) → ℝ)
    (q : Config ι F V E) : ℝ :=
  ∑ e, f e (q.2 e) + ∑ v, w v (q.1 v)

/-- The electric and on-site energies are a diagonal operator in the basis of product states. -/
theorem sum_linkEmb_add_sum_matterEmb [Fintype V] [Fintype E] (f : E → F → ℝ)
    (w : V → (ι → ℕ) → ℝ) :
    ∑ e, (fockSystem χ u hc Λ m).linkEmb e (fluxOperator fun l ↦ (f e l : ℂ)) +
        ∑ v, (fockSystem χ u hc Λ m).matterEmb v (diagEnd fun n ↦ (w v n : ℂ)) =
      diagonalEnd (configBasis ι F V E) fun q ↦ (fockEnergy f w q : ℂ) := by
  refine (configBasis ι F V E).ext fun q ↦ ?_
  rw [diagonalEnd_basis, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    tensorBasisBasis_apply]
  simp only [fluxOperator_tensorBasis, diagEnd_tensorBasis]
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul, fockEnergy]
  push_cast
  rfl

end System

/-! ### One mode at every vertex -/

/-- The gauge system with one bosonic mode at every vertex, with background charges `s`. -/
abbrev system : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End ℂ (F →₀ ℂ))
    (fun _ : V ↦ Module.End ℂ (Fock Unit)) (Module.End ℂ (StateSpace Unit F V E)) :=
  fockSystem χ u hc Λ fun v ↦ BosonMatter.matter c (s v)

/-! ### The hopping terms -/

/-- The hopping term of a link followed forwards, from its target to its source. -/
abbrev hopForward (e : E) : Module.End ℂ (StateSpace Unit F V E) :=
  (system χ u hc Λ s).hopping (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))

/-- The hopping term of a link followed backwards, from its source to its target. -/
abbrev hopBackward (e : E) : Module.End ℂ (StateSpace Unit F V E) :=
  (system χ u hc Λ s).hopping (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))

theorem hopForward_eq (e : E) : hopForward χ u hc Λ s e =
    (system χ u hc Λ s).matterEmb (Λ.src e) (cr ()) * ((system χ u hc Λ s).linkEmb e (raise u) *
      (system χ u hc Λ s).matterEmb (Λ.dst e) (an ())) := by
  simp only [hopForward, GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

theorem hopBackward_eq (e : E) : hopBackward χ u hc Λ s e =
    (system χ u hc Λ s).matterEmb (Λ.dst e) (cr ()) * ((system χ u hc Λ s).linkEmb e (lower u) *
      (system χ u hc Λ s).matterEmb (Λ.src e) (an ())) := by
  simp only [hopBackward, GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The occupations after a boson has moved from `y` to `x`. -/
def hopCfg (x y : V) (n : V → Unit → ℕ) : V → Unit → ℕ :=
  Function.update (Function.update n y (n y - Boson.e ())) x (n x + Boson.e ())

/-- The amplitude `√n_y √(n_x + 1)` of a hop from `y` to `x`. -/
def hopAmp (x y : V) (n : V → Unit → ℕ) : ℂ :=
  Boson.sq (n y ()) * Boson.sq (n x () + 1)

theorem hopForward_tensorBasis (e : E) (he : Λ.src e ≠ Λ.dst e) (n : V → Unit → ℕ) (l : E → F) :
    hopForward χ u hc Λ s e (tensorBasis ℂ n l) = hopAmp (Λ.src e) (Λ.dst e) n •
      tensorBasis ℂ (hopCfg (Λ.src e) (Λ.dst e) n) (Function.update l e (l e + u)) := by
  rw [hopForward_eq, mul_apply_eq_comp, mul_apply_eq_comp, an_tensorBasis, map_smul,
    raise_tensorBasis, map_smul, cr_tensorBasis, smul_smul, Function.update_of_ne he]
  rfl

theorem hopBackward_tensorBasis (e : E) (he : Λ.src e ≠ Λ.dst e) (n : V → Unit → ℕ) (l : E → F) :
    hopBackward χ u hc Λ s e (tensorBasis ℂ n l) = hopAmp (Λ.dst e) (Λ.src e) n •
      tensorBasis ℂ (hopCfg (Λ.dst e) (Λ.src e) n) (Function.update l e (l e - u)) := by
  rw [hopBackward_eq, mul_apply_eq_comp, mul_apply_eq_comp, an_tensorBasis, map_smul,
    lower_tensorBasis, map_smul, cr_tensorBasis, smul_smul, Function.update_of_ne he.symm]
  rfl

theorem hopCfg_hopCfg {x y : V} (hxy : x ≠ y) {n : V → Unit → ℕ} (hy : n y () ≠ 0) :
    hopCfg y x (hopCfg x y n) = n := by
  funext v
  by_cases hvy : v = y
  · subst hvy
    simp [hopCfg, hxy.symm, sub_e_add_e hy]
  · by_cases hvx : v = x
    · subst hvx
      simp [hopCfg, hvy, add_e_sub_e]
    · simp [hopCfg, hvx, hvy]

theorem star_bosonSq (k : ℕ) : star (Boson.sq k) = Boson.sq k := Complex.conj_ofReal _

theorem hopAmp_hopCfg {x y : V} (hxy : x ≠ y) {n : V → Unit → ℕ} (hy : n y () ≠ 0) :
    hopAmp y x (hopCfg x y n) = star (hopAmp x y n) := by
  have h1 : n y () - 1 + 1 = n y () := Nat.sub_one_add_one hy
  rw [hopAmp, hopAmp, star_mul', star_bosonSq, star_bosonSq, mul_comm]
  simp [hopCfg, hxy.symm, h1]

/-- **The two hopping terms of a link are adjoint**, with the amplitudes `√(n_y (n_x + 1))`. -/
theorem isAdjointPair_hopping [Finite V] [Finite E] (e : E) (he : Λ.src e ≠ Λ.dst e) :
    IsAdjointPair (configBasis Unit F V E) (hopForward χ u hc Λ s e) (hopBackward χ u hc Λ s e)
      (fun q ↦ hopAmp (Λ.src e) (Λ.dst e) q.1) (fun q ↦ hopAmp (Λ.dst e) (Λ.src e) q.1)
      (fun q ↦ (hopCfg (Λ.src e) (Λ.dst e) q.1, Function.update q.2 e (q.2 e + u)))
      (fun q ↦ (hopCfg (Λ.dst e) (Λ.src e) q.1, Function.update q.2 e (q.2 e - u))) where
  left q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply, hopForward_tensorBasis χ u hc Λ s e he]
  right q := by
    rw [tensorBasisBasis_apply, tensorBasisBasis_apply, hopBackward_tensorBasis χ u hc Λ s e he]
  left_inv q hq := by
    have h : q.1 (Λ.dst e) () ≠ 0 := fun h ↦ hq (by simp [hopAmp, h])
    exact ⟨Prod.ext (hopCfg_hopCfg he h) (by simp), hopAmp_hopCfg he h⟩
  right_inv q hq := by
    have h : q.1 (Λ.src e) () ≠ 0 := fun h ↦ hq (by simp [hopAmp, h])
    exact ⟨Prod.ext (hopCfg_hopCfg he.symm h) (by simp), hopAmp_hopCfg he.symm h⟩

/-! ### The Hamiltonian -/

section Hamiltonian

variable {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ)
  (W : V → ℕ → ℝ) (t : E → ℂ)

/-- The Kogut–Susskind couplings: the closed paths `plaq p` and their reverses with the couplings
`β p` and their conjugates, the electric energy `f e` of the flux on the link `e`, the energy `W v`
of the occupation of the vertex `v`, and the hopping amplitudes `t e` along the link `e` and their
conjugates against it. -/
def couplings : (system χ u hc Λ s).KogutSusskind (P ⊕ P) (E ⊕ E) where
  electric e := fluxOperator fun l ↦ (f e l : ℂ)
  electric_mem _ := fluxOperator_mem_invariants χ u hc _
  mass v := diagEnd fun n ↦ (W v (n ()) : ℂ)
  mass_mem v := BosonMatter.diagEnd_mem_invariants c (s v) _
  plaquette := withReverse Λ plaq
  plaquetteCoupling := Sum.elim β fun p ↦ star (β p)
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t fun e ↦ star (t e)

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The Hamiltonian of the theory with bosonic matter** on the finite combinations of the product
states. -/
def hermitianHamiltonian : Module.End ℂ (StateSpace Unit F V E) :=
  (couplings χ u hc Λ s plaq β f W t).interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant.** -/
theorem commute_gauge_hermitianHamiltonian (g : V → G) :
    Commute ((system χ u hc Λ s).gauge g : Module.End ℂ (StateSpace Unit F V E))
      (hermitianHamiltonian χ u hc Λ s plaq β f W t) :=
  (couplings χ u hc Λ s plaq β f W t).commute_gauge_hamiltonian g

/-- The energy `Σ_e f_e(l_e) + Σ_v W_v(n_v)` of a configuration. -/
abbrev diagEnergy (q : Config Unit F V E) : ℝ :=
  fockEnergy f (fun v n ↦ W v (n ())) q

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The hopping terms and the magnetic terms, each with its adjoint. -/
def flowTerms : E ⊕ P → Module.End ℂ (StateSpace Unit F V E) :=
  Sum.elim (fun e ↦ t e • hopForward χ u hc Λ s e + star (t e) • hopBackward χ u hc Λ s e) fun p ↦
    β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
      star (β p) • (system χ u hc Λ s).wilsonLoop (plaq p).2.reverse

/-- **The Hamiltonian is a diagonal operator plus the hopping and magnetic terms.** -/
theorem hermitianHamiltonian_eq :
    hermitianHamiltonian χ u hc Λ s plaq β f W t =
      diagonalEnd (configBasis Unit F V E) (fun q ↦ (diagEnergy f W q : ℂ)) +
        ∑ a, flowTerms χ u hc Λ s plaq β t a := by
  rw [show diagEnergy f W = fockEnergy f fun v n ↦ W v (n ()) from rfl,
    ← sum_linkEmb_add_sum_matterEmb χ u hc Λ fun v ↦ BosonMatter.matter c (s v)]
  simp only [hermitianHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term,
    couplings, Sum.elim_inl, Sum.elim_inr, withReverse, flowTerms, Finset.sum_add_distrib]
  abel

end Hamiltonian

end BoseMatter

end LGT

end
