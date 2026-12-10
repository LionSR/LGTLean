/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Defs
import LGTLean.Realization.RepresentationBasis

/-!
# Lattice gauge theory with fermions and untruncated links in the representation basis

The gauge theory of `LGT.SU2Lattice` on an arbitrary lattice, with the links no longer truncated:
every link carries the representation basis `⊕_J V_J ⊗ V_J^*` over all irreducible
representations `J` of the gauge group (`LGT.RepBasis.Space`, finitely supported wave functions),
with the link variable of the fundamental representation given by intertwiners between the
blocks `J` and the finitely many blocks `K` of `J ⊗ ½` (`LGT.RepBasis.Coupling`). On every vertex
sits a site of two-colour fermions transforming in the fundamental representation, made global
by Jordan–Wigner strings. The electric energy is any function `f J` of the representation on the
link, for the Kogut–Susskind Hamiltonian `f J = (g²/2) J(J + 1)`.

The Hamiltonian is gauge invariant on every lattice and for every ordering of the vertices; the
global fermions satisfy the canonical anticommutation relations. For `SU(2)` with all
representations `J ∈ ½ℕ` this is the untruncated theory; the truncated theories are the
restrictions of the coupling (`LGT.RepBasis.Coupling.restrict`), and `LGT.SU2Lattice` is the
five-dimensional truncation at `J ≤ ½`.

The statements hold for every coupling satisfying the intertwining relations; the explicit
Clebsch–Gordan coupling of `SU(2)` for every `J` is `LGT.SU2Irreps.coupling`, and the theory with
it is `LGT.SU2Lattice.Untruncated`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, Proposition 3 (`CGS`), lines 460–493 and 569–573;
Zohar, Cirac and Reznik, arXiv:1503.02312v2, `USum`, lines 2199–2251, and lines 450–530
(fermionic matter).

## Main definitions

* `LGT.RepBasis.electric` — a function of the representation on a link.
* `LGT.RepBasis.blockProj` — the projection onto one block.
* `LGT.SU2Lattice.RepBasis.system`, `LGT.SU2Lattice.RepBasis.hamiltonian`.

## Main results

* `LGT.RepBasis.electric_mem_invariants` — electric terms are invariant.
* `LGT.RepBasis.electric_mul_blockOp_mul_blockProj` — a function of the representation after a
  block operator that sends one block into one other block.
* `LGT.SU2Lattice.RepBasis.jwAnnihilation_jwCreation` — the global fermions.
* `LGT.SU2Lattice.RepBasis.commute_gauge_hamiltonian` — **gauge invariance**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]

/-- The electric operator `f(J)`, a function of the representation of the link: the scalar
`f J` on the block `J`. For `SU(2)` and `f J = J(J + 1)` it is the Casimir `J² = L² = R²`. -/
def electric (f : ι → ℂ) : Module.End ℂ (Space d) :=
  DFinsupp.mapRange.linearMap fun J ↦ f J • LinearMap.id

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
@[simp]
theorem electric_apply (f : ι → ℂ) (Ψ : Space d) (J : ι) : electric f Ψ J = f J • Ψ J := by
  simp [electric]

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem electric_single (f : ι → ℂ) (J : ι) (X : Matrix (d J) (d J) ℂ) :
    electric f (DFinsupp.single J X) = DFinsupp.single J (f J • X) := by
  simp [electric, DFinsupp.mapRange_single]

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem electric_mul_electric (f f' : ι → ℂ) :
    electric (d := d) f * electric f' = electric (f * f') := by
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  simp [smul_smul]

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Two functions of the representation commute. -/
theorem commute_electric (f f' : ι → ℂ) : Commute (electric (d := d) f) (electric f') := by
  rw [Commute, SemiconjBy, electric_mul_electric, electric_mul_electric, mul_comm]

variable (d) in
/-- The projection onto the block `J₀`, the function of the representation equal to `1` on `J₀`
and `0` elsewhere. For the trivial representation `J₀` it projects onto the link without flux,
the state `|0⟩` of arXiv:1503.02312v2, lines 1095–1104. -/
def blockProj (J₀ : ι) : Module.End ℂ (Space d) :=
  electric fun J ↦ if J = J₀ then 1 else 0

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem blockProj_single (J₀ J : ι) (X : Matrix (d J) (d J) ℂ) :
    blockProj d J₀ (DFinsupp.single J X) = if J = J₀ then DFinsupp.single J X else 0 := by
  rw [blockProj, electric_single]
  split_ifs <;> simp

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- A function of the representation that vanishes on `J₀` annihilates the block `J₀`. -/
theorem electric_mul_blockProj {f : ι → ℂ} {J₀ : ι} (hf : f J₀ = 0) :
    electric f * blockProj d J₀ = 0 := by
  rw [blockProj, electric_mul_electric]
  refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
  by_cases hJ : J = J₀
  · subst hJ
    simp [hf]
  · simp [hJ]

omit [∀ J, DecidableEq (d J)] in
/-- **A function of the representation after a block operator on one block.** If the block
operator couples the block `J₀` only to the block `K₀`, then `f(J) A P_{J₀} = f(K₀) A P_{J₀}`:
the states of the block `J₀` are sent into the block `K₀`, where `f(J)` is the scalar `f(K₀)`.
This is `L² U |0⟩ = C₂ U |0⟩` of arXiv:1503.02312v2, lines 1106–1127, for `J₀` trivial. -/
theorem electric_mul_blockOp_mul_blockProj (f : ι → ℂ) (nbr : ι → Finset ι)
    (a : ∀ J K, Matrix (d K) (d J) ℂ) (b : ∀ J K, Matrix (d J) (d K) ℂ) {J₀ K₀ : ι}
    (ha : ∀ K ∈ nbr J₀, K ≠ K₀ → a J₀ K = 0) :
    electric f * blockOp nbr a b * blockProj d J₀ =
      f K₀ • (blockOp nbr a b * blockProj d J₀) := by
  refine ext_single fun J X K ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.smul_apply, DFinsupp.smul_apply, electric_apply,
    blockProj_single]
  by_cases hJ : J = J₀
  · subst hJ
    simp only [ite_true, blockOp_single_apply]
    by_cases hK : K = K₀
    · rw [hK]
    · by_cases hmem : K ∈ nbr J
      · simp [hmem, ha K hmem hK]
      · simp [hmem]
  · simp [hJ]

variable {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ}

/-- **Electric terms are gauge invariant**: a function of the representation commutes with the
left and right translations. -/
theorem electric_mem_invariants (C : Coupling D Dj) (f : ι → ℂ) :
    electric f ∈ C.gaugeLink.invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
    refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_ <;>
    simp [Coupling.gaugeLink]

end RepBasis

namespace SU2Lattice

namespace RepBasis

open LGT.RepBasis

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) {ι : Type*} [DecidableEq ι]
  {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {DJ : ∀ J, G →* Matrix (d J) (d J) ℂ} (C : Coupling DJ D)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

variable (d V E) in
/-- The state space: a two-colour fermion site at every vertex and an untruncated link in the
representation basis at every link. -/
abbrev StateSpace : Type _ :=
  (⨂[ℂ] _ : V, SU2Fermion.Site) ⊗[ℂ] (⨂[ℂ] _ : E, LGT.RepBasis.Space d)

/-- The gauge system on the lattice `Λ`, with the link of the coupling `C` on every link. -/
def system :
    GaugeSystem Λ D (fun _ ↦ Module.End ℂ (LGT.RepBasis.Space d))
      (fun _ ↦ Module.End ℂ SU2Fermion.Site) (Module.End ℂ (StateSpace d V E)) :=
  GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) (fun _ ↦ SU2Fermion.matter D)

variable [LinearOrder V] [Fintype V]

/-- **The global fermions satisfy the canonical anticommutation relations** on the whole
lattice. -/
theorem jwAnnihilation_jwCreation (x y : V) (a b : Fin 2) :
    (system D C Λ).jwAnnihilation τ x a * (system D C Λ).jwCreation τ y b +
      (system D C Λ).jwCreation τ y b * (system D C Λ).jwAnnihilation τ x a =
      if x = y ∧ a = b then 1 else 0 := by
  convert GaugeSystem.jwAnnihilation_jwCreation (system D C Λ)
    (fun _ ↦ SU2Fermion.isJWString_parity D) (fun _ ↦ SU2Fermion.isCAR D) x y a b

variable [Fintype E] {P : Type*} [Fintype P]

/-- The couplings: the electric energy `f J` on every link, the mass `m v` times the fermion
number at every vertex, the magnetic couplings `β` of the closed paths `plaq`, and the hopping
amplitudes `t` along and `t'` against every link. -/
def couplings (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : ι → ℂ) (m : V → ℂ)
    (t t' : E → ℂ) : (system D C Λ).KogutSusskind P (E ⊕ E) where
  electric _ := electric f
  electric_mem _ := electric_mem_invariants C f
  mass v := m v • siteNumber
  mass_mem _ := Subalgebra.smul_mem _ (siteNumber_mem_invariants D) _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t t'

/-- **The Hamiltonian of lattice gauge theory with fermions and untruncated links.** -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : ι → ℂ) (m : V → ℂ)
    (t t' : E → ℂ) : Module.End ℂ (StateSpace d V E) :=
  (couplings D C Λ plaq β f m t t').fermionicHamiltonian τ

/-- The Hamiltonian as a sum of its terms. -/
theorem hamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : ι → ℂ) (m : V → ℂ)
    (t t' : E → ℂ) :
    hamiltonian D C Λ plaq β f m t t' =
      ∑ e, (system D C Λ).linkEmb e (electric f) +
        (∑ v, (system D C Λ).matterEmb v (m v • siteNumber) +
          (∑ p, β p • (system D C Λ).wilsonLoop (plaq p).2 +
            (∑ e, t e • (system D C Λ).fermionHopping τ
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (system D C Λ).fermionHopping τ
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [hamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    Fintype.sum_sum_type, couplings, Sum.elim_inl, Sum.elim_inr]

/-- **Gauge invariance** of lattice gauge theory with fermions and untruncated links, on every
lattice and for every ordering of the vertices. -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : ι → ℂ)
    (m : V → ℂ) (t t' : E → ℂ) (g : V → G) :
    Commute ((system D C Λ).gauge g : Module.End ℂ (StateSpace d V E))
      (hamiltonian D C Λ plaq β f m t t') :=
  (couplings D C Λ plaq β f m t t').commute_gauge_fermionicHamiltonian τ
    (fun _ ↦ SU2Fermion.parity_mem_invariants D) g

end RepBasis

end SU2Lattice

end LGT

end
