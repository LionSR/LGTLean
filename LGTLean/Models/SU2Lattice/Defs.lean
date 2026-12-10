/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2HalfGenerators
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.SU2Fermion

/-!
# `SU(2)` lattice gauge theory with fermions on a lattice, links truncated at `j ≤ ½`

The `SU(2)` lattice gauge theory of Zohar, Cirac and Reznik on an arbitrary lattice: on every
vertex a site of two-colour fermions (`LGT.SU2Fermion`), on every link the `SU(2)` link truncated
to the representations `j = 0, ½` (five states, `LGT.SU2Half`). The fermions are global through
Jordan–Wigner strings of the site parities, for an ordering of the vertices. The Hamiltonian is
`H = (g²/2) Σ_e J²_e + Σ_v m_v n_v + Σ_p β_p tr W(p)
  + Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + t'_e ψ†_{dst e} U_e† ψ_{src e})`,
with `n_v` the fermion number of the site, staggered masses `m_v`, and magnetic terms for any
family of closed paths, such as the plaquettes of a square lattice with their reverses for the
Hermitian conjugates.

The global fermions satisfy the canonical anticommutation relations on the whole lattice, and
the Hamiltonian is gauge invariant for every representation `D` with values of determinant one.
The open chain of `LGT.SU2Chain` is the instance on `LGT.Schwinger.chain`.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 2180–2260 (the `SU(2)` link
truncated at `J_max = ½`) and lines 450–530 (fermionic matter); Kühn, Zohar, Cirac and Bañuls,
arXiv:1505.04441, `KogutSusskindHamiltonian`, lines 61–67 (the one-dimensional model).

## Main definitions

* `LGT.SU2Lattice.system`, `LGT.SU2Lattice.hamiltonian`.
* `LGT.SU2Lattice.siteNumber` — the fermion number `n = n_r + n_g` of a site.

## Main results

* `LGT.SU2Lattice.jwAnnihilation_jwCreation` and the other relations — the global fermions.
* `LGT.SU2Lattice.hamiltonian_eq` — the Hamiltonian as a sum of its terms.
* `LGT.SU2Lattice.commute_gauge_hamiltonian` — **gauge invariance**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SU2Lattice

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)

/-- The fermion number of a site, `n = n_r + n_g`: `0`, `1` and `2` on the three sectors. -/
def siteNumber : Module.End ℂ SU2Fermion.Site where
  toFun p := (0, p.2.1, 2 * p.2.2)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' z p := by ext <;> simp; ring

theorem siteNumber_eq : siteNumber = ∑ a, SU2Fermion.number a := by
  refine LinearMap.ext fun p ↦ ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext i) <;> (try fin_cases i) <;>
    simp [siteNumber, SU2Fermion.number, SU2Half.ε, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring

/-- Creating a fermion raises the fermion number by one. -/
theorem siteNumber_mul_cdag (a : Fin 2) :
    siteNumber * SU2Fermion.cdag a = SU2Fermion.cdag a * (siteNumber + 1) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, siteNumber,
    SU2Fermion.cdag, LinearMap.coe_mk, AddHom.coe_mk]
  ext <;> simp [Matrix.mulVec, dotProduct]
  ring

/-- Annihilating a fermion lowers the fermion number by one. -/
theorem siteNumber_mul_c (a : Fin 2) :
    siteNumber * SU2Fermion.c a = SU2Fermion.c a * (siteNumber - 1) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, siteNumber,
    SU2Fermion.c, LinearMap.coe_mk, AddHom.coe_mk]
  ext
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, Prod.snd_sub, mul_eq_mul_right_iff]
    exact Or.inl (by ring)
  · simp

/-- The fermion number commutes with the parity. -/
theorem commute_siteNumber_parity : Commute siteNumber SU2Fermion.parity := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [Module.End.mul_apply, siteNumber, SU2Fermion.parity, LinearMap.coe_mk,
    AddHom.coe_mk]

theorem siteNumber_mem_invariants : siteNumber ∈ (SU2Fermion.matter D).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  refine LinearMap.ext fun p ↦ ?_
  change SU2Fermion.secondQ (D g) (siteNumber p) = siteNumber (SU2Fermion.secondQ (D g) p)
  ext <;> simp [siteNumber]; ring

include hD in
theorem casimir_mem_invariants : SU2Half.casimirL ∈ (SU2Half.gaugeLink D hD).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
    refine LinearMap.ext fun p ↦ ?_ <;>
    simp only [Module.End.mul_apply, SU2Half.casimirL_apply] <;>
    ext <;> simp [SU2Half.gaugeLink]

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

variable (V E) in
/-- The state space: a two-colour fermion site at every vertex and a truncated link at every
link. -/
abbrev StateSpace : Type _ :=
  (⨂[ℂ] _ : V, SU2Fermion.Site) ⊗[ℂ] (⨂[ℂ] _ : E, SU2Half.Space)

/-- The gauge system of the model on the lattice `Λ`. -/
def system :
    GaugeSystem Λ D (fun _ ↦ Module.End ℂ SU2Half.Space)
      (fun _ ↦ Module.End ℂ SU2Fermion.Site) (Module.End ℂ (StateSpace V E)) :=
  GaugeSystem.tensor Λ (fun _ ↦ SU2Half.gaugeLink D hD) (fun _ ↦ SU2Fermion.matter D)

/-- The string elements: the parity of every site. -/
abbrev τ : V → Module.End ℂ SU2Fermion.Site :=
  fun _ ↦ SU2Fermion.parity

variable [LinearOrder V] [Fintype V]

/-- **The global fermions satisfy the canonical anticommutation relations** on the whole
lattice: `{ψ_{x,a}, ψ†_{y,b}} = δ_{xy} δ_{ab}`. -/
theorem jwAnnihilation_jwCreation (x y : V) (a b : Fin 2) :
    (system D hD Λ).jwAnnihilation τ x a * (system D hD Λ).jwCreation τ y b +
      (system D hD Λ).jwCreation τ y b * (system D hD Λ).jwAnnihilation τ x a =
      if x = y ∧ a = b then 1 else 0 := by
  convert GaugeSystem.jwAnnihilation_jwCreation (system D hD Λ)
    (fun _ ↦ SU2Fermion.isJWString_parity D) (fun _ ↦ SU2Fermion.isCAR D) x y a b

/-- `{ψ_{x,a}, ψ_{y,b}} = 0`. -/
theorem jwAnnihilation_anticomm (x y : V) (a b : Fin 2) :
    (system D hD Λ).jwAnnihilation τ x a * (system D hD Λ).jwAnnihilation τ y b +
      (system D hD Λ).jwAnnihilation τ y b * (system D hD Λ).jwAnnihilation τ x a = 0 :=
  GaugeSystem.jwAnnihilation_anticomm _ (fun _ ↦ SU2Fermion.isJWString_parity D)
    (fun _ ↦ SU2Fermion.isCAR D) x y a b

/-- `{ψ†_{x,a}, ψ†_{y,b}} = 0`. -/
theorem jwCreation_anticomm (x y : V) (a b : Fin 2) :
    (system D hD Λ).jwCreation τ x a * (system D hD Λ).jwCreation τ y b +
      (system D hD Λ).jwCreation τ y b * (system D hD Λ).jwCreation τ x a = 0 :=
  GaugeSystem.jwCreation_anticomm _ (fun _ ↦ SU2Fermion.isJWString_parity D)
    (fun _ ↦ SU2Fermion.isCAR D) x y a b

variable [Fintype E] {P : Type*} [Fintype P]

/-- The couplings of the model: the electric energy `(g²/2) J²` on every link, the mass `m v`
times the fermion number at every vertex, the magnetic couplings `β` of the closed paths `plaq`,
and the hopping amplitudes `t` along and `t'` against every link. -/
def couplings (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ) (m : V → ℂ)
    (t t' : E → ℂ) : (system D hD Λ).KogutSusskind P (E ⊕ E) where
  electric _ := (g2 / 2) • SU2Half.casimirL
  electric_mem _ := Subalgebra.smul_mem _ (casimir_mem_invariants D hD) _
  mass v := m v • siteNumber
  mass_mem _ := Subalgebra.smul_mem _ (siteNumber_mem_invariants D) _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Sum.elim
    (fun e ↦ ⟨Λ.src e, Λ.dst e, .forward e (.nil (Λ.dst e))⟩)
    (fun e ↦ ⟨Λ.dst e, Λ.src e, .backward e (.nil (Λ.src e))⟩)
  hopCoupling := Sum.elim t t'

/-- **The Hamiltonian of `SU(2)` lattice gauge theory with fermions** on the lattice `Λ`. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ) (m : V → ℂ)
    (t t' : E → ℂ) : Module.End ℂ (StateSpace V E) :=
  (couplings D hD Λ plaq β g2 m t t').fermionicHamiltonian τ

/-- The Hamiltonian as a sum of its terms. -/
theorem hamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ) (m : V → ℂ)
    (t t' : E → ℂ) :
    hamiltonian D hD Λ plaq β g2 m t t' =
      ∑ e, (system D hD Λ).linkEmb e ((g2 / 2) • SU2Half.casimirL) +
        (∑ v, (system D hD Λ).matterEmb v (m v • siteNumber) +
          (∑ p, β p • (system D hD Λ).wilsonLoop (plaq p).2 +
            (∑ e, t e • (system D hD Λ).fermionHopping τ
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (system D hD Λ).fermionHopping τ
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [hamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    Fintype.sum_sum_type, couplings, Sum.elim_inl, Sum.elim_inr]

/-- **Gauge invariance** of `SU(2)` lattice gauge theory with fermions, on every lattice, for
every ordering of the vertices and every representation `D` of determinant one. Source:
arXiv:1503.02312v2, lines 2180–2260; arXiv:1505.04441, lines 68–72. -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ)
    (m : V → ℂ) (t t' : E → ℂ) (g : V → G) :
    Commute ((system D hD Λ).gauge g : Module.End ℂ (StateSpace V E))
      (hamiltonian D hD Λ plaq β g2 m t t') :=
  (couplings D hD Λ plaq β g2 m t t').commute_gauge_fermionicHamiltonian τ
    (fun _ ↦ SU2Fermion.parity_mem_invariants D) g

end SU2Lattice

end LGT

end
