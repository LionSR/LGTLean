/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.ZNLimit
import LGTLean.Gauge.DivergenceFree
import LGTLean.Realization.HypercubicWindings
import LGTLean.Reduction.FluxDuality

/-!
# Self-duality of the `ℤ_N` gauge theory in `3 + 1` dimensions

The review of Zohar, Cirac and Reznik (arXiv:1503.02312v2, lines 1046–1050) and the proposal
arXiv:1303.5040v3 (lines 1622–1624) derive the phase structure of the pure `ℤ_N` gauge theory in
`3 + 1` dimensions from its self-duality, which they state without proof. This file proves the
self-duality of the Hamiltonian

`H(λ, β) = -(λ/2) Σ_e (P_e + P_e†) - (β/2) Σ_p (Q_p + Q_p†)`

on the periodic cubic lattice `(ℤ_L)^3`, for every `N`, every `L` and all couplings, in finite
volume and exactly.

*The dual lattice.* The links of the dual cubic lattice are the plaquettes, each in the direction
of its normal, and its plaquettes are the links. After a reflection of the torus the incidence
matrix of links and plaquettes is therefore minus its own transpose
(`LGT.CubicDuality.curl_transpose`), and `LGTLean.Reduction.FluxDuality` applies.

*The states.* The Gauss law without charges is `div l = 0`. On the torus the gauge-invariant
states decompose further by the electric flux `Φ ∈ ℤ_N^3` through the three coordinate planes,
which `H` conserves. The dual of an electric flux is 't Hooft's magnetic twist `m`: phases
`ω^{m_k}` on the plaquettes normal to the axis `k` along this axis. The duality is

`H_m(λ, β)` on the states of electric flux `Φ` ≅ `H_Φ(β, λ)` on the states of electric flux `m`

(`LGT.CubicDuality.unitarilyEquivalent_twistedHamiltonian`). For `Φ = m = 0` it is the
self-duality of the theory of the source, and the eigenvalues of `H(λ, 1)` are `λ` times those of
`H(1/λ, 1)`, with multiplicities (`LGT.CubicDuality.finrank_eigenspace_hamiltonianZN`). In
another electric flux sector the dual theory has a twist: on the torus the duality maps the whole
gauge-invariant space of `H(λ, β)` to the states without electric flux of all the twisted theories
`H_Φ(β, λ)`.

**Scope restriction (finite lattice):** the sources derive from the self-duality a transition
between electric and magnetic confinement for `N < N_c ≈ 6` and a third phase for `N > N_c`. The
self-duality alone does not give a phase transition, and nothing about phases is proved here. See
`docs/paper-gaps/zcr16_zn_self_duality.tex`.

## Main definitions

* `LGT.CubicDuality.curl` — the incidence matrix of links and plaquettes modulo `N`.
* `LGT.CubicDuality.electricFlux`, `LGT.CubicDuality.fluxSector` — electric flux through the
  coordinate planes, and the gauge-invariant states of a given electric flux.
* `LGT.CubicDuality.twistedHamiltonian` — the Hamiltonian in a magnetic background.

## Main results

* `LGT.CubicDuality.exists_curl_mulVec_add_tube_iff` — plaquette operators connect all
  divergence-free flux configurations of the same electric flux.
* `LGT.CubicDuality.iSupIndep_fluxSector_and_iSup_eq` — the gauge-invariant states are the direct
  sum of the electric flux sectors.
* `LGT.CubicDuality.unitarilyEquivalent_twistedHamiltonian` — electric–magnetic duality.
* `LGT.CubicDuality.unitarilyEquivalent_hamiltonianZN` — self-duality.
* `LGT.CubicDuality.finrank_eigenspace_hamiltonianZN` — self-duality of the spectrum.
-/

open Matrix ZMod Finset

noncomputable section

namespace LGT

namespace CubicDuality

open AbelianFlux FluxDuality ZNLimit QuantumDouble GroupElement

variable {N L : ℕ}

/-- The links of the cubic lattice `(ℤ_L)^3`. A plaquette is labelled in the same way, by a vertex
and its normal direction. -/
abbrev Link (L : ℕ) : Type := (Fin 3 → ZMod L) × Fin 3

/-! ### Plaquettes and the curl -/

/-- **The plaquette with normal direction `k`** at the vertex `x`, in the plane of the directions
`k + 1`, `k + 2`. -/
def cubicPlaquette (L : ℕ) (p : Link L) : Σ x : Fin 3 → ZMod L, (hypercubicTorus L 3).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 (p.2 + 1) (p.2 + 2)⟩

variable (N L) in
/-- **The curl**: the number of times, modulo `N`, that a plaquette follows a link. -/
def curl : Matrix (Link L) (Link L) (ZMod N) :=
  of fun e p ↦ reduce (Link L) N (cubicPlaquette L p).2.flow e

theorem curl_apply (e p : Link L) : curl N L e p =
    (if e = (p.1, p.2 + 1) then 1 else 0) +
      (if e = (p.1 + Pi.single (p.2 + 1) 1, p.2 + 2) then 1 else 0) -
        (if e = (p.1 + Pi.single (p.2 + 2) 1, p.2 + 1) then 1 else 0) -
          (if e = (p.1, p.2 + 2) then 1 else 0) := by
  simp only [curl, of_apply, reduce_apply, cubicPlaquette, flow_hypercubicPlaquette,
    Pi.sub_apply, Pi.add_apply, Pi.single_apply, Int.cast_sub, Int.cast_add, Int.cast_ite,
    Int.cast_one, Int.cast_zero]

variable (L) in
/-- **The reflection of the links** through the origin, `(x, k) ↦ (-x, k)`. -/
def reflect : Link L ≃ Link L :=
  (Equiv.neg _).prodCongr (Equiv.refl _)

@[simp]
theorem reflect_apply (e : Link L) : reflect L e = (-e.1, e.2) :=
  rfl

theorem reflect_symm : (reflect L).symm = reflect L :=
  rfl

/-- **The dual of the cubic lattice is the cubic lattice**: the transposed curl is the negative of
the curl after a reflection of the lattice. The link of the dual lattice through a plaquette has
the direction of its normal, and the plaquettes of the dual lattice around a link are normal to
it. -/
theorem curl_transpose : (curl N L)ᵀ = -(curl N L).submatrix (reflect L) (reflect L) := by
  ext ⟨x, k⟩ ⟨y, j⟩
  have h₁ : ∀ e : Fin 3 → ZMod L, -x = -y + e ↔ y = x + e := fun e ↦ by
    constructor <;> intro h
    · linear_combination h
    · rw [h]; abel
  have h₂ : -x = -y ↔ x = y := neg_inj
  simp only [transpose_apply, Matrix.neg_apply, submatrix_apply, curl_apply, reflect_apply,
    Prod.mk.injEq, h₁, h₂, eq_comm (a := y) (b := x)]
  fin_cases k <;> fin_cases j <;> simp

/-! ### Divergence and electric flux -/

section Flux

variable [NeZero L]

/-- The transposed curl of a link field is the sum around the plaquettes. -/
theorem curl_transpose_mulVec (A : Link L → ZMod N) (p : Link L) :
    ((curl N L)ᵀ *ᵥ A) p = A (p.1, p.2 + 1) + A (p.1 + Pi.single (p.2 + 1) 1, p.2 + 2) -
      A (p.1 + Pi.single (p.2 + 2) 1, p.2 + 1) - A (p.1, p.2 + 2) := by
  simp only [mulVec, dotProduct, transpose_apply, curl_apply, sub_mul, add_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The electric flux** of a flux configuration through the plane `x_μ = -1` normal to the
direction `μ`: the electric winding of a divergence-free configuration. -/
def electricFlux (l : Link L → ZMod N) (μ : Fin 3) : ZMod N :=
  ∑ x : Fin 3 → ZMod L, if x μ + 1 = 0 then l (x, μ) else 0

/-- **Flux tubes along the three coordinate axes**, with flux `Φ_μ` along the axis `μ`. -/
def tube (Φ : Fin 3 → ZMod N) (e : Link L) : ZMod N :=
  if ∀ ν, ν ≠ e.2 → e.1 ν = 0 then Φ e.2 else 0

omit [NeZero L] in
theorem tube_reflect (Φ : Fin 3 → ZMod N) : tube Φ ∘ reflect L = tube Φ := by
  funext e
  simp [tube]

theorem dotProduct_grad (φ : (Fin 3 → ZMod L) → ZMod N) (l : Link L → ZMod N) :
    (fun e ↦ φ ((hypercubicTorus L 3).src e) - φ ((hypercubicTorus L 3).dst e)) ⬝ᵥ l =
      ∑ v, φ v * (hypercubicTorus L 3).divergence l v := by
  simp only [Lattice.divergence, dotProduct, mul_sub, sub_mul, Finset.mul_sum, mul_ite, mul_zero,
    Finset.sum_sub_distrib]
  congr 1 <;>
  · rw [Finset.sum_comm]
    simp

theorem curl_transpose_grad (φ : (Fin 3 → ZMod L) → ZMod N) :
    (curl N L)ᵀ *ᵥ (fun e ↦ φ ((hypercubicTorus L 3).src e) - φ ((hypercubicTorus L 3).dst e)) =
      0 := by
  funext p
  rw [curl_transpose_mulVec]
  dsimp only
  rw [add_right_comm p.1 (Pi.single (p.2 + 2) 1) (Pi.single (p.2 + 1) 1)]
  simp

/-- The link field `a_μ` on the links of direction `μ` that end at `x_μ = 0`. -/
def flat (a : Fin 3 → ZMod N) (e : Link L) : ZMod N :=
  if e.1 e.2 + 1 = 0 then a e.2 else 0

theorem dotProduct_flat (a : Fin 3 → ZMod N) (l : Link L → ZMod N) :
    flat a ⬝ᵥ l = ∑ μ, a μ * electricFlux l μ := by
  simp only [dotProduct, flat, electricFlux, Fintype.sum_prod_type_right, Finset.mul_sum, mul_ite,
    mul_zero, ite_mul, zero_mul]

theorem curl_transpose_flat (a : Fin 3 → ZMod N) :
    (curl N L)ᵀ *ᵥ (flat a : Link L → ZMod N) = 0 := by
  funext ⟨x, k⟩
  rw [curl_transpose_mulVec]
  fin_cases k <;> simp [flat]

theorem divergence_curl_mulVec (n : Link L → ZMod N) :
    (hypercubicTorus L 3).IsDivergenceFree (curl N L *ᵥ n) := fun v ↦ by
  have h := dotProduct_grad (Pi.single v 1) (curl N L *ᵥ n)
  rw [dotProduct_mulVec, ← mulVec_transpose, curl_transpose_grad, zero_dotProduct] at h
  simpa [Pi.single_apply] using h.symm

theorem electricFlux_curl_mulVec (n : Link L → ZMod N) (μ : Fin 3) :
    electricFlux (curl N L *ᵥ n) μ = 0 := by
  have h := dotProduct_flat (Pi.single μ 1) (curl N L *ᵥ n)
  rw [dotProduct_mulVec, ← mulVec_transpose, curl_transpose_flat, zero_dotProduct] at h
  simpa [Pi.single_apply] using h.symm

theorem electricFlux_add (l l' : Link L → ZMod N) (μ : Fin 3) :
    electricFlux (l + l') μ = electricFlux l μ + electricFlux l' μ := by
  simp only [electricFlux, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

theorem divergence_apply (l : Link L → ZMod N) (v : Fin 3 → ZMod L) :
    (hypercubicTorus L 3).divergence l v = ∑ μ, (l (v, μ) - l (v - Pi.single μ 1, μ)) := by
  simp only [Lattice.divergence, Fintype.sum_prod_type_right, ← eq_sub_iff_add_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_sub_distrib]

theorem divergence_tube (Φ : Fin 3 → ZMod N) :
    (hypercubicTorus L 3).IsDivergenceFree (tube Φ : Link L → ZMod N) := fun v ↦ by
  rw [divergence_apply]
  refine Finset.sum_eq_zero fun μ _ ↦ sub_eq_zero.mpr ?_
  have h : (∀ ν, ν ≠ μ → v ν = 0) ↔ ∀ ν, ν ≠ μ → (v - Pi.single μ 1 : Fin 3 → ZMod L) ν = 0 :=
    forall₂_congr fun ν hν ↦ by simp [hν]
  simp only [tube, h]

theorem electricFlux_tube (Φ : Fin 3 → ZMod N) :
    electricFlux (tube Φ : Link L → ZMod N) = Φ := by
  funext μ
  rw [electricFlux, Finset.sum_eq_single (Pi.single μ (-1))]
  · have h : ∀ ν, ν ≠ μ → (Pi.single μ (-1) : Fin 3 → ZMod L) ν = 0 := fun ν hν ↦ by simp [hν]
    simp only [tube, Pi.single_eq_same, neg_add_cancel, ite_true]
    exact ite_eq_left h
  · intro x _ hx
    split_ifs with h₁
    · refine ite_eq_right fun h₂ ↦ hx (funext fun ν ↦ ?_)
      by_cases hν : ν = μ
      · subst hν
        rw [Pi.single_eq_same]
        exact eq_neg_of_add_eq_zero_left h₁
      · rw [show x ν = 0 from h₂ ν hν, Pi.single_eq_of_ne hν]
    · rfl
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **A link field whose sum around every plaquette vanishes** is a gradient plus the field `flat`
of its windings. -/
theorem exists_eq_flat_sub_grad {A : Link L → ZMod N} (hA : (curl N L)ᵀ *ᵥ A = 0) :
    ∃ (a : Fin 3 → ZMod N) (φ : (Fin 3 → ZMod L) → ZMod N), A = flat a -
      fun e ↦ φ ((hypercubicTorus L 3).src e) - φ ((hypercubicTorus L 3).dst e) := by
  let g : Link L → Multiplicative (ZMod N) := fun e ↦ .ofAdd (A e)
  have hp : ∀ x k, A (x, k + 1) + A (x + Pi.single (k + 1) 1, k + 2) -
      A (x + Pi.single (k + 2) 1, k + 1) - A (x, k + 2) = 0 := fun x k ↦
    (curl_transpose_mulVec A (x, k)).symm.trans (congrFun hA (x, k))
  have hflat : ∀ p, (hypercubicPlaquettes L 3 p).2.holonomy g = 1 := by
    rintro ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    rw [hypercubicPlaquettes, holonomy_hypercubicPlaquette]
    change A (x, μ) + A (x + Pi.single μ 1, ν) + -A (x + Pi.single ν 1, μ) + -A (x, ν) = 0
    have h₀ : A (x, 1) + A (x + Pi.single 1 1, 2) - A (x + Pi.single 2 1, 1) - A (x, 2) = 0 :=
      hp x 0
    have h₁ : A (x, 2) + A (x + Pi.single 2 1, 0) - A (x + Pi.single 0 1, 2) - A (x, 0) = 0 :=
      hp x 1
    have h₂ : A (x, 0) + A (x + Pi.single 0 1, 1) - A (x + Pi.single 1 1, 0) - A (x, 1) = 0 :=
      hp x 2
    fin_cases μ <;> fin_cases ν <;> simp at hμν ⊢
    · linear_combination h₂
    · linear_combination -h₁
    · linear_combination h₀
  refine ⟨fun μ ↦ (hypercubicWinding g μ).toAdd, fun x ↦ (boxGauge hflat x).toAdd,
    funext fun e ↦ ?_⟩
  have h : (boxGauge hflat e.1).toAdd + A e - (boxGauge hflat (e.1 + Pi.single e.2 1)).toAdd =
      flat (fun μ ↦ (hypercubicWinding g μ).toAdd) e := by
    have h := congrArg Multiplicative.toAdd (congrFun (gaugeAct_boxGauge hflat) e)
    rw [tupleConfig, apply_ite Multiplicative.toAdd] at h
    exact (sub_eq_add_neg _ _).trans h
  simp only [Pi.sub_apply]
  linear_combination h

/-- **The flux sectors of the cubic lattice**: the flux configurations that plaquette operators
reach from the flux tubes `Φ` are the solutions of the Gauss law `div l = 0` with electric flux
`Φ`. -/
theorem exists_curl_mulVec_add_tube_iff (Φ : Fin 3 → ZMod N) [NeZero N] (l : Link L → ZMod N) :
    (∃ n, curl N L *ᵥ n + tube Φ = l) ↔
      (hypercubicTorus L 3).IsDivergenceFree l ∧ electricFlux l = Φ := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨fun v ↦ ?_, funext fun μ ↦ ?_⟩
    · rw [Lattice.divergence_add, divergence_curl_mulVec n v, divergence_tube Φ v, add_zero]
    · rw [electricFlux_add, electricFlux_curl_mulVec, zero_add, electricFlux_tube]
  · rintro ⟨hdiv, hflux⟩
    have h : ∃ n, curl N L *ᵥ n = l - tube Φ := by
      rw [exists_mulVec_eq_iff]
      intro A hA
      obtain ⟨a, φ, rfl⟩ := exists_eq_flat_sub_grad hA
      have h₁ : electricFlux (l - tube Φ) = 0 := funext fun μ ↦ by
        have := electricFlux_add (l - tube Φ) (tube Φ) μ
        rwa [sub_add_cancel, electricFlux_tube, hflux, right_eq_add] at this
      have h₂ : ∀ v, (hypercubicTorus L 3).divergence (l - tube Φ) v = 0 := fun v ↦ by
        have := Lattice.divergence_add (Λ := hypercubicTorus L 3) (l - tube Φ) (tube Φ) v
        rwa [sub_add_cancel, divergence_tube Φ v, hdiv v, add_zero, eq_comm] at this
      rw [sub_dotProduct, dotProduct_grad, dotProduct_flat, h₁]
      simp [h₂]
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by rw [hn, sub_add_cancel]⟩

end Flux

/-! ### The Hamiltonian -/

section Hamiltonian

variable [NeZero N] [NeZero L]

variable (N L) in
/-- **The `ℤ_N` Hamiltonian on the cubic lattice `(ℤ_L)^3` in a magnetic background**: the
Kogut–Susskind Hamiltonian `-(λ/2) Σ_e (P_e + P_e†) - (β/2) Σ_p (ω^{t_p} Q_p + h.c.)`, with
`t = tube m`: the plaquettes with normal direction `k` on the axis `k` carry the phase `ω^{m_k}`,
't Hooft's twist by the magnetic flux `m`. Source: arXiv:1503.02312v2, lines 864–866, for `m = 0`
and `β = 1`. -/
def twistedHamiltonian (lam β : ℝ) (m : Fin 3 → ZMod N) :
    Module.End ℂ ((Link L → ZMod N) →₀ ℂ) :=
  PureFlux.hamiltonian (zmodPairing N (zmodChar N) (zmodChar_pow N)) 1
    (zmodPairing_one N (zmodChar N) (zmodChar_pow N)) (hypercubicTorus L 3)
    (PureFlux.withReverse (hypercubicTorus L 3) (cubicPlaquette L))
    (Sum.elim (fun p ↦ ((-(β / 2) : ℝ) : ℂ) * stdAddChar (tube m p))
      fun p ↦ ((-(β / 2) : ℝ) : ℂ) * stdAddChar (-tube m p))
    fun _ a ↦ ((-(lam / 2) : ℝ) : ℂ) * (clockPhase N a + starRingEnd ℂ (clockPhase N a))

theorem clockPhase_eq_stdAddChar (a : ZMod N) : clockPhase N a = stdAddChar a := by
  rw [stdAddChar_apply, toCircle_apply, clockPhase]
  congr 1
  push_cast
  ring

theorem twistedHamiltonian_eq (lam β : ℝ) (m : Fin 3 → ZMod N) :
    twistedHamiltonian N L lam β m =
      hamiltonian (curl N L) (fun _ ↦ (lam / 2 : ℂ)) (fun _ ↦ (β / 2 : ℂ)) (tube m) := by
  have h : ∀ p, (fun e ↦ (cubicPlaquette L p).2.flow e • (1 : ZMod N)) = fun e ↦ curl N L e p :=
    fun p ↦ funext fun e ↦ by simp [curl]
  have h' : ∀ p, (fun e ↦ (cubicPlaquette L p).2.reverse.flow e • (1 : ZMod N)) =
      -fun e ↦ curl N L e p := fun p ↦ funext fun e ↦ by
    simp [curl, Lattice.Path.flow_reverse]
  rw [twistedHamiltonian, PureFlux.hamiltonian_eq, hamiltonian, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finsupp.lhom_ext fun l z ↦ ?_
    simp only [LinearMap.neg_apply, diagEnd_single, ← Finsupp.single_neg, ← neg_mul,
      ← Finset.sum_neg_distrib, clockPhase_eq_stdAddChar, AddChar.map_neg_eq_conj]
    congr 2
    exact Finset.sum_congr rfl fun e _ ↦ by push_cast; ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr, h, h', AbelianFlux.raise_neg,
      smul_add, smul_smul, neg_add, ← neg_smul]
    push_cast
    simp only [neg_mul]

/-- **Without a twist the Hamiltonian is that of the source**, with one term for every plaquette
`μ < ν`. -/
theorem twistedHamiltonian_zero (lam β : ℝ) :
    twistedHamiltonian N L lam β 0 =
      hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam β := by
  have hr : ∀ (x : Fin 3 → ZMod L) (μ ν : Fin 3),
      reduce (Link L) N (hypercubicPlaquette x ν μ).flow =
        -reduce (Link L) N (hypercubicPlaquette x μ ν).flow := fun x μ ν ↦ by
    rw [← map_neg, flow_hypercubicPlaquette, flow_hypercubicPlaquette]
    congr 1
    abel
  have hf : ∀ (x : Fin 3 → ZMod L) (μ ν : Fin 3),
      raise (𝕜 := ℂ) (reduce (Link L) N (hypercubicPlaquette x ν μ).flow) +
          lower (reduce (Link L) N (hypercubicPlaquette x ν μ).flow) =
        raise (reduce (Link L) N (hypercubicPlaquette x μ ν).flow) +
          lower (reduce (Link L) N (hypercubicPlaquette x μ ν).flow) := fun x μ ν ↦ by
    rw [hr x μ ν, AbelianFlux.raise_neg, ← AbelianFlux.raise_neg (-reduce _ _ _), neg_neg, add_comm]
  have hs : ∀ f : {μν : Fin 3 × Fin 3 // μν.1 < μν.2} → Module.End ℂ ((Link L → ZMod N) →₀ ℂ),
      ∑ q, f q = f ⟨(0, 1), by decide⟩ + (f ⟨(0, 2), by decide⟩ + f ⟨(1, 2), by decide⟩) :=
    fun f ↦ by
      rw [show (Finset.univ : Finset {μν : Fin 3 × Fin 3 // μν.1 < μν.2}) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h₀ : twistedHamiltonian N L lam β 0 =
      hamiltonianZN (hypercubicTorus L 3) (cubicPlaquette L) N lam β := by
    rw [twistedHamiltonian, hamiltonianZN]
    congr 2 <;>
    · funext p
      simp [tube]
  rw [h₀, hamiltonianZN_eq, hamiltonianZN_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hs, Fin.sum_univ_three]
  change _ • (raise (reduce (Link L) N (hypercubicPlaquette x 1 2).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 1 2).flow)) +
    _ • (raise (reduce (Link L) N (hypercubicPlaquette x 2 0).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 2 0).flow)) +
    _ • (raise (reduce (Link L) N (hypercubicPlaquette x 0 1).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 0 1).flow)) =
    _ • (raise (reduce (Link L) N (hypercubicPlaquette x 0 1).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 0 1).flow)) +
    (_ • (raise (reduce (Link L) N (hypercubicPlaquette x 0 2).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 0 2).flow)) +
    _ • (raise (reduce (Link L) N (hypercubicPlaquette x 1 2).flow) +
      lower (reduce (Link L) N (hypercubicPlaquette x 1 2).flow)))
  rw [hf x 0 2]
  abel

/-- **The flux sector of `Φ`**: the states of the fluxes with `div l = 0`, the Gauss law without
charges, and electric flux `Φ` through the coordinate planes. -/
def fluxSector (Φ : Fin 3 → ZMod N) : Submodule ℂ ((Link L → ZMod N) →₀ ℂ) :=
  Finsupp.supported ℂ ℂ {l | (hypercubicTorus L 3).IsDivergenceFree l ∧ electricFlux l = Φ}

theorem fluxSector_eq (Φ : Fin 3 → ZMod N) :
    (fluxSector Φ : Submodule ℂ ((Link L → ZMod N) →₀ ℂ)) = sector (curl N L) (tube Φ) :=
  congrArg _ (Set.ext fun l ↦ (exists_curl_mulVec_add_tube_iff Φ l).symm)

/-- **The electric flux is conserved.** -/
theorem twistedHamiltonian_mem_fluxSector (lam β : ℝ) (m Φ : Fin 3 → ZMod N)
    {ψ : (Link L → ZMod N) →₀ ℂ} (hψ : ψ ∈ fluxSector Φ) :
    twistedHamiltonian N L lam β m ψ ∈ fluxSector Φ := by
  rw [fluxSector_eq] at hψ ⊢
  rw [twistedHamiltonian_eq]
  exact hamiltonian_mem_sector _ _ _ _ _ hψ

omit [NeZero N] in
/-- **The flux sectors are independent and span the gauge-invariant states**, the states supported
on the fluxes with `div l = 0`. -/
theorem iSupIndep_fluxSector_and_iSup_eq :
    iSupIndep (fluxSector (N := N) (L := L)) ∧ ⨆ Φ, fluxSector (N := N) (L := L) Φ =
      Finsupp.supported ℂ ℂ {l | (hypercubicTorus L 3).IsDivergenceFree l} := by
  constructor
  · intro Φ
    have h : ⨆ (Φ') (_ : Φ' ≠ Φ), fluxSector (N := N) (L := L) Φ' ≤
        Finsupp.supported ℂ ℂ {l | electricFlux l ≠ Φ} :=
      iSup₂_le fun Φ' hΦ ↦ Finsupp.supported_mono fun l hl hl' ↦ hΦ (hl.2.symm.trans hl')
    have hd : Disjoint {l | (hypercubicTorus L 3).IsDivergenceFree l ∧ electricFlux l = Φ}
        {l | electricFlux l ≠ Φ} := Set.disjoint_left.mpr fun l hl hl' ↦ hl' hl.2
    exact (Finsupp.disjoint_supported_supported hd).mono_right h
  · simp only [fluxSector, ← Finsupp.supported_iUnion]
    congr 1
    ext l
    simp

/-- **Electric–magnetic duality of the `ℤ_N` gauge theory in `3 + 1` dimensions**: on
the cubic lattice `(ℤ_L)^3` the theory with electric coupling `λ`, magnetic coupling `β` and
magnetic twist `m`, on the states of electric flux `Φ`, is unitarily equivalent to the theory with
electric coupling `β`, magnetic coupling `λ` and magnetic twist `Φ`, on the states of electric
flux `m`. -/
theorem unitarilyEquivalent_twistedHamiltonian (lam β : ℝ) (Φ m : Fin 3 → ZMod N) :
    UnitarilyEquivalent (twistedHamiltonian N L β lam Φ) (fluxSector m)
      (twistedHamiltonian N L lam β m) (fluxSector Φ) := by
  have h := unitarilyEquivalent_self (curl N L) (reflect L) curl_transpose
    (fun _ ↦ (lam / 2 : ℂ)) (fun _ ↦ (β / 2 : ℂ)) (tube Φ) (tube m)
  rw [reflect_symm, tube_reflect, tube_reflect] at h
  rw [twistedHamiltonian_eq, twistedHamiltonian_eq, fluxSector_eq, fluxSector_eq]
  exact h

/-- **The `ℤ_N` gauge theory in `3 + 1` dimensions is self-dual**: on the gauge-invariant states
without electric flux around the torus, `H(λ, β)` is unitarily equivalent to `H(β, λ)`.
Source: arXiv:1503.02312v2, lines 1046–1050; arXiv:1303.5040v3, lines 1622–1624, both without
proof. -/
theorem unitarilyEquivalent_hamiltonianZN (lam β : ℝ) :
    UnitarilyEquivalent
      (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N β lam) (fluxSector 0)
      (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam β) (fluxSector 0) := by
  rw [← twistedHamiltonian_zero, ← twistedHamiltonian_zero]
  exact unitarilyEquivalent_twistedHamiltonian lam β 0 0

/-- **Self-duality of the spectrum of the source's Hamiltonian** `H(λ)`, with magnetic coupling
`1`: on the gauge-invariant states without electric flux around the torus, the eigenvalues of
`H(λ)` are `λ` times those of `H(1/λ)`, with the same multiplicities. The self-dual point is
`λ = 1`. Source: arXiv:1503.02312v2, lines 864–866 and 1046–1050. -/
theorem finrank_eigenspace_hamiltonianZN {lam : ℝ} (hlam : lam ≠ 0) (E : ℂ) :
    Module.finrank ℂ ↥(Module.End.eigenspace
        (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam 1) (lam * E) ⊓
          fluxSector 0) =
      Module.finrank ℂ ↥(Module.End.eigenspace
        (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam⁻¹ 1) E ⊓
          fluxSector 0) := by
  rw [← (unitarilyEquivalent_hamiltonianZN lam 1).finrank_eigenspace_inf]
  have h := smul_hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam lam⁻¹ 1
  rw [mul_inv_cancel₀ hlam, mul_one] at h
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have he : Module.End.eigenspace
      (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N 1 lam) (lam * E) =
        Module.End.eigenspace
          (hamiltonianZN (hypercubicTorus L 3) (hypercubicPlaquettes L 3) N lam⁻¹ 1) E := by
    ext ψ
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, ← h, LinearMap.smul_apply,
      mul_smul, (smul_right_injective _ hl).eq_iff]
  rw [he]

end Hamiltonian

end CubicDuality

end LGT
