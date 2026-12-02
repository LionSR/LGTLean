/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.HardCoreBoson
import Mathlib.Algebra.Module.BigOperators

/-!
# Abelian gauge theory with hard-core matter on a lattice

On an arbitrary lattice, every link carries a flux in an additive group `F` and every vertex is
empty or occupied. The gauge group acts through a character `c`: the flux `l` carries the
character `χ_l`, the link variable raises the flux by `u` with `χ_u = c`, and an occupied vertex
`v` has charge `1 - s v` and an empty one `-s v`, for background charges `s`.

The Hamiltonian has an electric term on every link, a function of its flux; a mass term on
every vertex; a magnetic term for every chosen closed path (a plaquette), a multiple of its
Wilson loop; and a hopping term on every link in both directions. For integer flux this is the
`U(1)` theory with hard-core bosons of Zohar and Cirac, arXiv:1905.00652v2, lines 299–336
(`Qdef`, `Gdef`, `GaussG`), on a general lattice; on the open chain it is the lattice Schwinger
model.

This file defines the model and computes the action of its terms on product basis states
`|occ⟩ ⊗ |l⟩`, which is how statements about it are proved.

## Main definitions

* `LGT.FluxMatter.system` — the gauge system.
* `LGT.FluxMatter.couplings`, `LGT.FluxMatter.hamiltonian` — the Kogut–Susskind couplings and
  the Hamiltonian.

## Main results

* `LGT.FluxMatter.commute_gauge_hamiltonian` — gauge invariance.
* `LGT.FluxMatter.hamiltonian_eq` — the Hamiltonian as a sum of its terms.
* `LGT.FluxMatter.hopping_forward_tensorBasis`, `LGT.FluxMatter.hopping_backward_tensorBasis` —
  a hopping term moves a particle across a link and changes the flux on it by `u`.
* `LGT.FluxMatter.wilsonLoop_tensorBasis` — a Wilson loop shifts the fluxes by `u` times the flow
  of the loop.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-- The state space: two states for every vertex and a flux in `F` for every link. -/
abbrev StateSpace (𝕜 : Type*) [CommRing 𝕜] (F V E : Type*) : Type _ :=
  (⨂[𝕜] _ : V, (Bool →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (F →₀ 𝕜))

/-- The gauge system: links with flux in `F` and hard-core boson matter with background charges
`s`, both for the character `c`. -/
def system : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (Bool →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Bool →₀ 𝕜) Λ
    (fun _ ↦ gaugeLink χ u hc) (fun v ↦ HardCoreBoson.matter c (s v))

/-! ### The action of site operators on product basis states -/

theorem linkEmb_tensorBasis (e : E) (K : Module.End 𝕜 (F →₀ 𝕜)) (occ : V → Bool) (l : E → F)
    (y : F) (a : 𝕜) (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (system χ u hc Λ s).linkEmb e K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 occ (Function.update l e y) :=
  GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : E ↦ F) (XM := fun _ : V ↦ Bool)
    _ _ _ e K occ l y a hK

theorem matterEmb_tensorBasis (v : V) (K : Module.End 𝕜 (Bool →₀ 𝕜)) (occ : V → Bool)
    (l : E → F) (b : Bool) (a : 𝕜) (hK : K (Finsupp.single (occ v) 1) = Finsupp.single b a) :
    (system χ u hc Λ s).matterEmb v K (tensorBasis 𝕜 occ l) =
      a • tensorBasis 𝕜 (Function.update occ v b) l :=
  GaugeSystem.tensor_matterEmb_tensorBasis (XL := fun _ : E ↦ F) (XM := fun _ : V ↦ Bool)
    _ _ _ v K occ l b a hK

theorem fluxOperator_tensorBasis (e : E) (f : F → 𝕜) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).linkEmb e (fluxOperator f) (tensorBasis 𝕜 occ l) =
      f (l e) • tensorBasis 𝕜 occ l := by
  have h := linkEmb_tensorBasis χ u hc Λ s e (fluxOperator f) occ l (l e) (f (l e))
    (by simp only [fluxOperator, diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

theorem number_tensorBasis (v : V) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).matterEmb v (number 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 occ l := by
  have h := matterEmb_tensorBasis χ u hc Λ s v (number 𝕜) occ l (occ v)
    (if occ v then 1 else 0) (number_single _ _)
  rwa [Function.update_eq_self] at h

theorem annihilate_tensorBasis (v : V) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).matterEmb v (annihilate 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 1 else 0 : 𝕜) • tensorBasis 𝕜 (Function.update occ v false) l :=
  matterEmb_tensorBasis χ u hc Λ s v _ occ l false _ (by cases occ v <;> simp)

theorem create_tensorBasis (v : V) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).matterEmb v (create 𝕜) (tensorBasis 𝕜 occ l) =
      (if occ v then 0 else 1 : 𝕜) • tensorBasis 𝕜 (Function.update occ v true) l :=
  matterEmb_tensorBasis χ u hc Λ s v _ occ l true _ (by cases occ v <;> simp)

theorem raise_tensorBasis (e : E) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).linkEmb e (raise u) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e + u)) := by
  rw [linkEmb_tensorBasis χ u hc Λ s e _ occ l (l e + u) 1 (raise_single _ _ _), one_smul]

theorem lower_tensorBasis (e : E) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).linkEmb e (lower u) (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (Function.update l e (l e - u)) := by
  rw [linkEmb_tensorBasis χ u hc Λ s e _ occ l (l e - u) 1 (lower_single _ _ _), one_smul]

/-! ### The hopping terms -/

/-- The hopping term of the link `e` followed forwards: a particle moves from the target of `e`
to its source and the flux on `e` rises by `u`. -/
theorem hopping_forward (e : E) :
    (system χ u hc Λ s).hopping (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) =
      (system χ u hc Λ s).matterEmb (Λ.src e) (create 𝕜) *
        ((system χ u hc Λ s).linkEmb e (raise u) *
          (system χ u hc Λ s).matterEmb (Λ.dst e) (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The hopping term of the link `e` followed backwards: a particle moves from the source of `e`
to its target and the flux on `e` falls by `u`. -/
theorem hopping_backward (e : E) :
    (system χ u hc Λ s).hopping (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) =
      (system χ u hc Λ s).matterEmb (Λ.dst e) (create 𝕜) *
        ((system χ u hc Λ s).linkEmb e (lower u) *
          (system χ u hc Λ s).matterEmb (Λ.src e) (annihilate 𝕜)) := by
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, Finset.univ_unique,
    Finset.sum_singleton, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one]
  rfl

/-- The occupations after a particle has moved from `y` to `x`. -/
def hopCfg (x y : V) (occ : V → Bool) : V → Bool :=
  Function.update (Function.update occ y false) x true

/-- The amplitude of a hop from `y` to `x`: one if `y` is occupied and `x` empty, zero
otherwise. -/
def hopAmp (𝕜 : Type*) [CommRing 𝕜] (x y : V) (occ : V → Bool) : 𝕜 :=
  (if occ y then 1 else 0) * (if occ x then 0 else 1)

theorem hopping_forward_tensorBasis (e : E) (he : Λ.src e ≠ Λ.dst e) (occ : V → Bool)
    (l : E → F) :
    (system χ u hc Λ s).hopping (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))
        (tensorBasis 𝕜 occ l) =
      hopAmp 𝕜 (Λ.src e) (Λ.dst e) occ •
        tensorBasis 𝕜 (hopCfg (Λ.src e) (Λ.dst e) occ) (Function.update l e (l e + u)) := by
  rw [hopping_forward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, raise_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne he]
  rfl

theorem hopping_backward_tensorBasis (e : E) (he : Λ.src e ≠ Λ.dst e) (occ : V → Bool)
    (l : E → F) :
    (system χ u hc Λ s).hopping (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))
        (tensorBasis 𝕜 occ l) =
      hopAmp 𝕜 (Λ.dst e) (Λ.src e) occ •
        tensorBasis 𝕜 (hopCfg (Λ.dst e) (Λ.src e) occ) (Function.update l e (l e - u)) := by
  rw [hopping_backward, Module.End.mul_apply, Module.End.mul_apply, annihilate_tensorBasis,
    map_smul, lower_tensorBasis, map_smul, create_tensorBasis, smul_smul,
    Function.update_of_ne he.symm]
  rfl

/-! ### Wilson lines -/

theorem system_U_apply (e : E) (i j : Unit) :
    (system χ u hc Λ s).U e i j = (system χ u hc Λ s).linkEmb e (raise u) :=
  rfl

theorem system_Urev_apply (e : E) (i j : Unit) :
    (system χ u hc Λ s).Urev e i j = (system χ u hc Λ s).linkEmb e (lower u) :=
  rfl

/-- The Wilson line of a path shifts the flux on every link by `u` times the flow of the path
through it, and leaves the matter unchanged. -/
theorem wilsonLine_tensorBasis : ∀ {x y : V} (p : Λ.Path x y) (occ : V → Bool) (l : E → F),
    (system χ u hc Λ s).wilsonLine p () () (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (fun e ↦ l e + p.flow e • u)
  | _, _, .nil _, occ, l => by
    simp [Lattice.Path.flow]
  | _, _, .forward e p, occ, l => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      system_U_apply, Module.End.mul_apply, wilsonLine_tensorBasis p, raise_tensorBasis]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Lattice.Path.flow, add_smul, add_assoc, add_comm u]
    · simp [Lattice.Path.flow, he]
  | _, _, .backward e p, occ, l => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton, system_Urev_apply, Module.End.mul_apply, wilsonLine_tensorBasis p,
      lower_tensorBasis]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Lattice.Path.flow, add_smul, sub_eq_add_neg, add_assoc, add_comm (-u)]
    · simp [Lattice.Path.flow, he]

/-- A Wilson loop shifts the flux on every link by `u` times the flow of the loop through it. -/
theorem wilsonLoop_tensorBasis {x : V} (p : Λ.Path x x) (occ : V → Bool) (l : E → F) :
    (system χ u hc Λ s).wilsonLoop p (tensorBasis 𝕜 occ l) =
      tensorBasis 𝕜 occ (fun e ↦ l e + p.flow e • u) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, wilsonLine_tensorBasis]

/-! ### The Hamiltonian -/

/-- The Kogut–Susskind couplings: the closed paths `plaq p` of the plaquette terms with their
couplings `β p`, the electric energy `f e` of the flux on the link `e`, the mass coefficient
`m v` of the number operator at the vertex `v`, and the hopping amplitudes `t e` along the link
`e` and `t' e` against it. -/
def couplings {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) :
    (system χ u hc Λ s).KogutSusskind P (E ⊕ E) where
  electric e := fluxOperator (f e)
  electric_mem e := fluxOperator_mem_invariants χ u hc (f e)
  mass v := m v • HardCoreBoson.number 𝕜
  mass_mem v := Subalgebra.smul_mem _ (HardCoreBoson.number_mem_invariants c (s v)) _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t t'

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P]

/-- The Hamiltonian of the model. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜) (m : V → 𝕜)
    (t t' : E → 𝕜) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (couplings χ u hc Λ s plaq β f m t t').interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant.** -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜) (g : V → G) :
    Commute ((system χ u hc Λ s).gauge g : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (hamiltonian χ u hc Λ s plaq β f m t t') :=
  (couplings χ u hc Λ s plaq β f m t t').commute_gauge_hamiltonian g

/-- The Hamiltonian as a sum of its terms. -/
theorem hamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) :
    hamiltonian χ u hc Λ s plaq β f m t t' =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator (f e)) +
        (∑ v, (system χ u hc Λ s).matterEmb v (m v • number 𝕜) +
          (∑ p, β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
            (∑ e, t e • (system χ u hc Λ s).hopping
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (system χ u hc Λ s).hopping
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [hamiltonian, LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
    Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, couplings, Sum.elim_inl, Sum.elim_inr]

end FluxMatter

end LGT

end
