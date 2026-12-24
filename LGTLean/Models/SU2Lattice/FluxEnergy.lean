/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.Untruncated
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.Realization.SU2ClebschGordan
import LGTLean.Realization.SU2Generators
import LGTLean.Realization.SU2LinkCommute
import LGTLean.Realization.SU2Unitarity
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

The inner product is the one in which the Fock states of the vertices and the states `|j, m, m'⟩`
of the links are orthonormal (`LGT.SU2Lattice.Untruncated.orthoBasis`).

Source of the question: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, outlook (suitable
truncations of a compact gauge group such as `SU(2)`). Source of the model: Zohar and Burrello,
arXiv:1409.3085v2, lines 460–573.

## Main definitions

* `LGT.SU2Fermion.siteBasis` — the Fock states of a site of two-colour fermions.
* `LGT.SU2Lattice.Untruncated.orthoBasis` — the orthonormal basis of the state space.
* `LGT.SU2Irreps.fluxNumber` — the integer `n = 2 L_z` of a state `|j, m, m'⟩`.

## Main results

* `LGT.SU2Lattice.Untruncated.linkEntriesCommute` — the entries of all link variables commute.
* `LGT.SU2Lattice.Untruncated.isAdjoint_Urev` — `U⁻¹ = U†`.
* `LGT.SU2Lattice.Untruncated.mul_abs_flux_le` — **the electric field is bounded by the energy**.
* `LGT.SU2Lattice.Untruncated.add_mul_le_of_flux` — **the energy of a region of large flux**.
-/

open ManyBody Matrix MvPolynomial

noncomputable section

namespace LGT

namespace SU2Fermion

/-- **The Fock states of a site of two-colour fermions**: the empty state, the two one-particle
states and the pair. -/
def siteBasis : Module.Basis (Unit ⊕ Fin 2 ⊕ Unit) ℂ Site :=
  (Module.Basis.singleton Unit ℂ).prod
    ((Pi.basisFun ℂ (Fin 2)).prod (Module.Basis.singleton Unit ℂ))

end SU2Fermion

namespace SU2Irreps

/-! ### The third component of the electric field -/

/-- **The integer `n = 2 L_z`** of the state `|j, m, m'⟩` of the link, `j = k/2`. -/
def fluxNumber (x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : ℤ :=
  2 * (x.2.1 : ℕ) - x.1

/-- The generator `T_z` is diagonal on the monomials `x₀^{k-i} x₁^i`, with eigenvalue
`(k - 2i)/2`. -/
theorem spinGen_two (k : ℕ) :
    spinGen k 2 = Matrix.diagonal fun i : Fin (k + 1) ↦ ((k : ℂ) - 2 * (i : ℕ)) / 2 := by
  have hX : ∀ (j : Fin 2) (s : Fin 2 →₀ ℕ),
      X j * pderiv j (monomial s (1 : ℂ)) = (s j : ℂ) • monomial s (1 : ℂ) := fun j s ↦ by
    rw [pderiv_monomial, X, monomial_mul_monomial, one_mul, one_mul, smul_monomial, smul_eq_mul,
      mul_one]
    by_cases hs : s j = 0
    · simp [hs]
    · rw [add_tsub_cancel_of_le]
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 hs
  have h : ∀ i : Fin (k + 1), dsubst ((1 / 2 : ℂ) • SpinCover.pauli 2) (mono k i) =
      (((k : ℂ) - 2 * (i : ℕ)) / 2) • mono k i := fun i ↦ by
    have h0 := hX 0 (expo k i)
    have h1 := hX 1 (expo k i)
    rw [expo_apply_zero, Nat.cast_sub (Nat.lt_succ_iff.1 i.2)] at h0
    rw [expo_apply_one] at h1
    have e0 : linX ((1 / 2 : ℂ) • SpinCover.pauli 2) 0 = (1 / 2 : ℂ) • X 0 := by
      simp [linX, Fin.sum_univ_two, smul_eq_C_mul]
    have e1 : linX ((1 / 2 : ℂ) • SpinCover.pauli 2) 1 = -((1 / 2 : ℂ) • X 1) := by
      simp [linX, Fin.sum_univ_two, smul_eq_C_mul]
    rw [dsubst_apply, Fin.sum_univ_two, e0, e1, neg_mul, smul_mul_assoc, smul_mul_assoc, mono, h0,
      h1]
    module
  have hT : ((1 / 2 : ℂ) • SpinCover.pauli 2)ᵀ = (1 / 2 : ℂ) • SpinCover.pauli 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  ext i' i
  rw [spinGen, drep, hT, mat_apply, Derivation.coeFn_coe, h, coeff_smul, diagonal_apply, mono,
    coeff_monomial, smul_eq_mul]
  by_cases hi : i' = i
  · subst hi
    simp
  · have : expo k i ≠ expo k i' := fun he ↦ hi (Fin.ext (by
      rw [← expo_apply_one k i', ← expo_apply_one k i, he]))
    simp [hi, this]

/-- **`L_z |j, m, m'⟩ = (n/2) |j, m, m'⟩`.** -/
theorem leftGen_two_linkBasis (x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    leftGen ⊤ 2 (linkBasis x) = (((fluxNumber x : ℤ) / 2 : ℝ) : ℂ) • linkBasis x := by
  obtain ⟨K, a, b⟩ := x
  rw [linkBasis_apply, leftGen, RepBasis.leftGen_single, cutGen_top, ← DFinsupp.single_smul]
  simp only [spinGen_two]
  congr 1
  ext i j
  simp only [fluxNumber, diagonal_transpose, Matrix.neg_mul, Matrix.neg_apply, diagonal_mul,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true]
    push_cast
    ring
  · simp [h]

end SU2Irreps

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

section Basis

variable [Finite V] [Finite E]

variable (V E) in
/-- **The orthonormal basis of the state space**: Fock states at the vertices and the states
`|j, m, m'⟩` on the links. -/
def orthoBasis : Module.Basis ((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)))
    ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  LGT.RepBasis.stateBasis (fun k : ℕ ↦ Fin (k + 1)) (fun _ : V ↦ SU2Fermion.Site)
    (fun _ ↦ SU2Fermion.siteBasis) blockBasis

/-- The adjoint of a link operator on the state space. -/
theorem isAdjoint_linkEmb {A A' : Module.End ℂ (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))}
    (h : IsAdjoint linkBasis A A') (e : E) :
    IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e A)
      ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e A') :=
  IsAdjoint.lTensor (h.siteEnd (b := fun _ : E ↦ linkBasis))

/-- The adjoint of a matter operator on the state space. -/
theorem isAdjoint_matterEmb {A A' : Module.End ℂ SU2Fermion.Site}
    (h : IsAdjoint SU2Fermion.siteBasis A A') (v : V) :
    IsAdjoint (orthoBasis V E)
      ((RepBasis.system D (normCoupling D hD) Λ).matterEmb v A)
      ((RepBasis.system D (normCoupling D hD) Λ).matterEmb v A') :=
  IsAdjoint.rTensor (h.siteEnd (b := fun _ : V ↦ SU2Fermion.siteBasis))

/-- **`U⁻¹ = U†`**: the entry `U⁻¹_{ij}` is the adjoint of `U_{ji}`. -/
theorem isAdjoint_Urev (e : E) (i j : Fin 2) :
    IsAdjoint (orthoBasis V E) ((RepBasis.system D (normCoupling D hD) Λ).Urev e i j)
      ((RepBasis.system D (normCoupling D hD) Λ).U e j i) :=
  isAdjoint_linkEmb (D := D) (hD := hD) (Λ := Λ) (fun Ψ Φ ↦ by
    rw [← linkInnerHom_eq_basisInner, ← linkInnerHom_eq_basisInner]
    exact linkInnerHom_Urev hD i j Ψ Φ) e

/-- The third component of the electric field on a basis state. -/
theorem linkEmb_leftGen_orthoBasis (e : E)
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    (RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) (orthoBasis V E x) =
      (((fluxNumber (x.2 e) : ℤ) / 2 : ℝ) : ℂ) • orthoBasis V E x := by
  have hx : orthoBasis V E x = PiTensorProduct.tprod ℂ (fun v ↦ SU2Fermion.siteBasis (x.1 v)) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ linkBasis (x.2 e)) := by
    rw [orthoBasis, LGT.RepBasis.stateBasis, Module.Basis.tensorProduct_apply',
      Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
    rfl
  rw [hx]
  exact GaugeSystem.tensor_linkEmb_tprod_of_eq_smul Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun _ ↦ SU2Fermion.matter D) e (leftGen ⊤ 2) _ _ (leftGen_two_linkBasis (x.2 e))

end Basis

/-- **The entries of all link variables of the untruncated theory commute.** -/
theorem linkEntriesCommute : (RepBasis.system D (normCoupling D hD) Λ).LinkEntriesCommute := by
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
    (hE : IsEnergyBound (orthoBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    (i : Fin 2) (k : ℕ) (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    E₀ * (basisInner (orthoBasis V E) y y).re ≤
      (basisInner (orthoBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re +
        g2 / 2 * k * (if i = 0 then 1 else -1) * (basisInner (orthoBasis V E) y
          ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re +
            g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (orthoBasis V E) y y).re := by
  have hT : ∑ a, spinGen 1 a i i • leftGen ⊤ a =
      ((if i = 0 then 1 / 2 else -(1 / 2) : ℝ) : ℂ) • leftGen ⊤ 2 := by
    simp only [Fin.sum_univ_three, spinGen_one]
    fin_cases i <;> simp
  have h := (RepBasis.couplings D (normCoupling D hD) Λ plaq β (casimir g2) m t
    t').le_of_isEnergyBound _ (linkEntriesCommute (D := D) (hD := hD) (Λ := Λ)) (e := e)
    (normCoupling_isInvertible hD) (fun i j ↦ isAdjoint_Urev e i j) (F := fun a ↦ leftGen ⊤ a)
    (T := fun a ↦ spinGen 1 a) (γ := g2 / 2) (fun a m m' ↦ leftGen_comm_U hD a m m')
    (by
      rw [sum_leftGen_top_mul_self]
      refine LinearMap.ext fun Ψ ↦ DFinsupp.ext fun J ↦ ?_
      simp [RepBasis.couplings, casimir, smul_smul]) hE i (c := 3 / 4) (ν := 1 / 4)
    (by
      simp only [Fin.sum_univ_three, spinGen_one, mul_apply, Fin.sum_univ_two]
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
    (hE : IsEnergyBound (orthoBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    (k : ℕ) (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :
    g2 / 2 * k * |(basisInner (orthoBasis V E) y
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re| ≤
      (basisInner (orthoBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re -
        E₀ * (basisInner (orthoBasis V E) y y).re +
          g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (orthoBasis V E) y y).re := by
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
    (hE : IsEnergyBound (orthoBasis V E) (hamiltonian D hD Λ plaq β g2 m t t') E₀) (e : E)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {Λ₀ : ℕ} (hΛ₀ : 1 ≤ Λ₀)
    {y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E}
    (hy : ∀ x, (orthoBasis V E).repr y x ≠ 0 → (Λ₀ : ℤ) ≤ σ * fluxNumber (x.2 e)) :
    (E₀ + g2 / 8 * (Λ₀ - 1) ^ 2) * (basisInner (orthoBasis V E) y y).re ≤
      (basisInner (orthoBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re := by
  obtain ⟨k, rfl⟩ : ∃ k, Λ₀ = k + 1 := ⟨Λ₀ - 1, by omega⟩
  have hN := re_basisInner_self_nonneg (orthoBasis V E) y
  -- the flux in the state `y`
  have hL : ((k + 1 : ℕ) / 2 : ℝ) * (basisInner (orthoBasis V E) y y).re ≤
      σ * (basisInner (orthoBasis V E) y
        ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re := by
    have := re_basisInner_le_of_diagonal (b := orthoBasis V E)
      (A := (-(σ : ℂ)) • (RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2))
      (a := fun x ↦ -(σ * fluxNumber (x.2 e) / 2)) (c := -((k + 1 : ℕ) / 2)) (y := y)
      (fun x ↦ by
        rw [LinearMap.smul_apply, linkEmb_leftGen_orthoBasis, smul_smul]
        congr 1
        push_cast
        ring)
      (fun x hx ↦ by
        have h1 : (((k + 1 : ℕ) : ℤ) : ℝ) ≤ ((σ * fluxNumber (x.2 e) : ℤ) : ℝ) := by
          exact_mod_cast hy x hx
        push_cast at h1 ⊢
        linarith)
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul,
      show (-(σ : ℂ)) = ((-(σ : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at this
    linarith
  have h : E₀ * (basisInner (orthoBasis V E) y y).re ≤
      (basisInner (orthoBasis V E) y (hamiltonian D hD Λ plaq β g2 m t t' y)).re -
        g2 / 2 * k * (σ * (basisInner (orthoBasis V E) y
          ((RepBasis.system D (normCoupling D hD) Λ).linkEmb e (leftGen ⊤ 2) y)).re) +
            g2 / 8 * (k ^ 2 + 2 * k) * (basisInner (orthoBasis V E) y y).re := by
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
