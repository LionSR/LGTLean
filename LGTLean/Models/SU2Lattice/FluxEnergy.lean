/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.SU2Lattice.DiracSea
import LGTLean.Models.SU2Lattice.FluxTruncation
import LGTLean.Realization.SU2Generators
import LGTLean.Realization.SU2LinkCommute
import LGTLean.Realization.SU2TorusCharge
import LGTLean.Reduction.DressedEnergy

/-!
# The energy of large electric flux in `SU(2)` lattice gauge theory

The untruncated Kogut–Susskind Hamiltonian `H` of `SU(2)` with two-colour fermions
(`LGT.SU2Lattice.Untruncated.hamiltonian`), on an arbitrary finite lattice and with arbitrary
magnetic couplings, masses and hopping amplitudes. On every link let `L_z` be the third component of
the left electric field and `n = 2 L_z ∈ ℤ`. If `E₀` is a lower bound of the energy, then a state
supported on `n ≥ Λ`, or on `n ≤ -Λ`, at one link has energy at least

`E₀ + (g²/8) (Λ - 1)²`

(`LGT.SU2Lattice.Untruncated.add_mul_le_of_flux`). The bound contains no constant of the magnetic
or gauge–matter terms and none of the lattice. More generally, for every state `y` and every `k`

`(g²/2) k |⟨y, L_z y⟩| ≤ ⟨y, (H - E₀) y⟩ + (g²/8) (k² + 2k) ‖y‖²`

(`LGT.SU2Lattice.Untruncated.mul_abs_flux_le`): the mean electric field of a state of energy
`E₀ + ω` is at most of order `√ω / g`.

The proof is `LGT.GaugeSystem.KogutSusskind.le_of_isEnergyBound` for auxiliary charges of spin `½`
polarized along `z`: `T_a = σ_a / 2`, so that `Σ_a (T_a)_{mm} L_a = ± L_z / 2`, `c = 3/4` and
`ν = 1/4`.

The inner product is the one in which the occupation states of the vertices
(`LGT.SU2Lattice.siteBasis`) and the states `|j, m, m'⟩` of the links are orthonormal
(`LGT.SU2Lattice.Untruncated.configBasis`).

Source of the question: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, outlook (suitable
truncations of a compact gauge group such as `SU(2)`). Source of the model: Zohar and Burrello,
arXiv:1409.3085v2, lines 460–573.

## Main results

* `LGT.SU2Lattice.Untruncated.linkEntriesCommute` — the entries of all link variables commute.
* `LGT.SU2Lattice.Untruncated.mul_abs_flux_le` — **the electric field is bounded by the energy**.
* `LGT.SU2Lattice.Untruncated.add_mul_le_of_flux` — **the energy of a region of large flux**.
-/

open ManyBody Matrix MvPolynomial

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq E] {Λ : Lattice V E}

section Basis

variable [DecidableEq V] [Finite V] [Finite E]

omit [DecidableEq V] [DecidableEq E] in
/-- The vectors of the basis are products of basis vectors of the vertices and the links. -/
theorem configBasis_apply (x : (V → SiteLabel) × (E → LinkLabel)) :
    configBasis V E x = PiTensorProduct.tprod ℂ (fun v ↦ SU2Fermion.siteBasis (x.1 v)) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ linkBasis (x.2 e)) :=
  productBasis_apply _ _ x

/-- The adjoint of a link operator on the state space. -/
theorem isAdjoint_linkEmb {A A' : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (h : IsAdjoint linkBasis A A') (e : E) :
    IsAdjoint (configBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e A)
      ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e A') :=
  GaugeSystem.isAdjoint_linkEmb (bM := fun _ : V ↦ SU2Fermion.siteBasis) h

/-- The adjoint of a matter operator on the state space. -/
theorem isAdjoint_matterEmb {A A' : Module.End ℂ SU2Fermion.Site}
    (h : IsAdjoint SU2Fermion.siteBasis A A') (v : V) :
    IsAdjoint (configBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).matterEmb v A)
      ((RepBasis.system D (normCoupling D hD) Λ).matterEmb v A') :=
  IsAdjoint.rTensor (h.siteEnd (b := fun _ : V ↦ SU2Fermion.siteBasis)) _

/-- The third component of the electric field on a basis state. -/
theorem linkEmb_leftGen_configBasis (e : E)
    (x : (V → SiteLabel) × (E → LinkLabel)) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) (configBasis V E x) =
      ((leftWeight (x.2 e) : ℂ) / 2) • configBasis V E x := by
  rw [configBasis_apply]
  exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ FermionFock.matter D) e (leftGen ⊤ 2) _ _ (leftGen_two_linkBasis (x.2 e))

end Basis

/-- **The entries of all link variables of the untruncated theory commute.** -/
theorem linkEntriesCommute [DecidableEq V] :
    (RepBasis.system D (normCoupling D hD) Λ).LinkEntriesCommute := by
  have key : ∀ {x y : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))} (e e' : E),
      Commute x y → Commute ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e x)
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e' y) := fun {x y} e e' h ↦ by
    by_cases he : e = e'
    · subst he
      exact h.map _
    · exact GaugeSystem.link_commute _ he _ _
  exact ⟨fun e e' a b c d ↦ key e e' (commute_normCoupling_U_U hD a b c d),
    fun e e' a b c d ↦ key e e' (commute_normCoupling_U_Urev hD a b c d),
    fun e e' a b c d ↦ key e e' (commute_normCoupling_Urev_Urev hD a b c d)⟩

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ} {m : V → ℂ} {t t' : E → ℂ}

/-- The bound for an auxiliary charge of spin `½` polarized along `z`, up (`i = 0`) or down. -/
theorem flux_le_aux {E₀ : ℝ}
    (hE : IsEnergyBound (configBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    (i : Fin 2) (k : ℕ) (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    E₀ * (basisInner (configBasis V E) y y).re ≤
      (basisInner (configBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re +
        g2 / 2 * k * (if i = 0 then 1 else -1) * (basisInner (configBasis V E) y
          ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re +
            g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (configBasis V E) y y).re := by
  have hT : ∑ a, spinGen 1 a i i • leftGen ⊤ a =
      ((if i = 0 then 1 / 2 else -(1 / 2) : ℝ) : ℂ) • leftGen ⊤ 2 := by
    simp only [Fin.sum_univ_three, spinGen_one]
    fin_cases i <;> simp
  have h := (RepBasis.couplings D (normCoupling D hD) Λ plaq β (casimir g2) m t
    t').le_of_isEnergyBound _ (linkEntriesCommute (D := D) (hD := hD) (Λ := Λ)) (e := e)
    (normCoupling_isInvertible hD) (fun i j ↦ ((isUnitary D hD Λ).link_adjoint e j i).symm)
    (F := fun a ↦ leftGen ⊤ a)
    (T := fun a ↦ spinGen 1 a) (γ := g2 / 2) (fun a m m' ↦ leftGen_comm_U hD a m m')
    (by
      rw [sum_leftGen_top_mul_self]
      refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
      simp [RepBasis.couplings, casimir, smul_smul]) hE i (c := 3 / 4) (ν := 1 / 4)
    (by
      simp only [Fin.sum_univ_three, spinGen_one, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring_nf <;> simp <;> ring)
    (by
      simp only [Fin.sum_univ_three, spinGen_one]
      fin_cases i <;> simp <;> ring) k y
  refine h.trans (le_of_eq ?_)
  rw [hT, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  · congr 1
    split_ifs <;> ring
  · ring

/-- **The electric field is bounded by the energy.** Let `E₀` be a lower bound of the energy of the
untruncated Hamiltonian `H` of `SU(2)` with fermions, on an arbitrary finite lattice and with
arbitrary magnetic couplings, masses and hopping amplitudes. For every state `y` of finite support,
every link and every `k`,
`(g²/2) k |⟨y, L_z y⟩| ≤ ⟨y, H y⟩ - E₀ ‖y‖² + (g²/8) (k² + 2k) ‖y‖²`. -/
theorem mul_abs_flux_le (hg : 0 ≤ g2) {E₀ : ℝ}
    (hE : IsEnergyBound (configBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    (k : ℕ) (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    g2 / 2 * k * |(basisInner (configBasis V E) y
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re| ≤
      (basisInner (configBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re -
        E₀ * (basisInner (configBasis V E) y y).re +
          g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (configBasis V E) y y).re := by
  have h0 := flux_le_aux hE e 0 k y
  have h1 := flux_le_aux hE e 1 k y
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  rw [← abs_of_nonneg (by positivity : 0 ≤ g2 / 2 * k), ← abs_mul, abs_le]
  constructor <;> linarith

/-- **The energy of a region of large flux.** Let `E₀` be a lower bound of the energy of the
untruncated Hamiltonian `H` of `SU(2)` with fermions. A state `y` supported on `n_e ≥ Λ₀`, or on
`n_e ≤ -Λ₀`, for the integer `n_e = 2 L_z` of one link `e`, has energy at least
`E₀ + (g²/8) (Λ₀ - 1)²`, on every finite lattice and for all magnetic couplings, masses and hopping
amplitudes. -/
theorem add_mul_le_of_flux (hg : 0 ≤ g2) {E₀ : ℝ}
    (hE : IsEnergyBound (configBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {Λ₀ : ℕ} (hΛ₀ : 1 ≤ Λ₀)
    {y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hy : ∀ x, (configBasis V E).repr y x ≠ 0 → (Λ₀ : ℤ) ≤ σ * leftWeight (x.2 e)) :
    (E₀ + g2 / 8 * (Λ₀ - 1) ^ 2) * (basisInner (configBasis V E) y y).re ≤
      (basisInner (configBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re := by
  obtain ⟨k, rfl⟩ : ∃ k, Λ₀ = k + 1 := ⟨Λ₀ - 1, by omega⟩
  have hN : 0 ≤ (basisInner (configBasis V E) y y).re :=
    (Complex.nonneg_iff.1 (basisInner_self_nonneg (configBasis V E) y)).1
  -- the flux in the state `y`
  have hL : ((k + 1 : ℕ) / 2 : ℝ) * (basisInner (configBasis V E) y y).re ≤
      σ * (basisInner (configBasis V E) y
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re := by
    have := re_basisInner_le_of_diagonal (b := configBasis V E)
      (A := (-(σ : ℂ)) • (RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2))
      (a := fun x ↦ -(σ * leftWeight (x.2 e) / 2)) (c := -((k + 1 : ℕ) / 2)) (y := y)
      (fun x ↦ by
        rw [LinearMap.smul_apply, linkEmb_leftGen_configBasis, smul_smul]
        congr 1
        push_cast
        ring)
      (fun x hx ↦ by
        have h1 : (((k + 1 : ℕ) : ℤ) : ℝ) ≤ ((σ * leftWeight (x.2 e) : ℤ) : ℝ) := by
          exact_mod_cast hy x hx
        push_cast at h1 ⊢
        linarith)
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul,
      show (-(σ : ℂ)) = ((-(σ : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at this
    linarith
  have h : E₀ * (basisInner (configBasis V E) y y).re ≤
      (basisInner (configBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re -
        g2 / 2 * k * (σ * (basisInner (configBasis V E) y
          ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re) +
            g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (configBasis V E) y y).re := by
    rcases hσ with rfl | rfl
    · have := flux_le_aux hE e 1 k y
      simp only [one_ne_zero, ite_false] at this
      push_cast
      linarith
    · have := flux_le_aux hE e 0 k y
      simp only [ite_true] at this
      push_cast
      linarith
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ g2 / 2 * k)
  push_cast at h2 ⊢
  nlinarith

end Untruncated

end SU2Lattice

end LGT
