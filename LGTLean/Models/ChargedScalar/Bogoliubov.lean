/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.GroundState
import LGTLean.Models.ChargedScalar.SelfAdjoint
import LGTLean.Realization.Bogoliubov

/-!
# The Bogoliubov transformation of a charged scalar field on a lattice

The Hamiltonian of a lattice gauge theory with an abelian flux group and a charged scalar field
`φ = a + b†` at every vertex, with on-site energies and pair terms

`A_v (n^a_v + n^b_v + 1) + g_v(n^a_v - n^b_v) + B_v (a†_v b†_v + b_v a_v)`

for real `A_v`, `B_v` with `|B_v| < A_v` and any function `g_v` of the charge, is unitarily
equivalent to the one without pair terms,

`√(A_v² - B_v²) (n^a_v + n^b_v + 1) + g_v(n^a_v - n^b_v)`,

with the hopping amplitudes `t_e` multiplied by `s_{src e} s_{dst e}`,
`s_v = ((A_v - B_v) / (A_v + B_v))^{1/4}`
(`LGT.ChargedScalar.exists_unitary_mem_graph_closure_iff`). Both Hamiltonians are unbounded, and the
statement is on their closures: the fluxes and the occupations are not truncated, and there is no
condition on the hopping amplitudes, the magnetic couplings, the electric energies or the lattice,
except that it is finite and has no loop at a vertex.

Without pair terms, the theorem on the ground state at strong coupling in
`LGTLean/Models/ChargedScalar/GroundState.lean` applies to on-site energies as above; this gives the
ground state for the mass and kinetic energies of the field together
(`LGT.ChargedScalar.exists_groundState_bogoliubov`). The boundary case `A_v = B_v`, a term
`M φ†_v φ_v` without kinetic energy, is excluded: there `s_v = 0`.

**Proof.** At one vertex the unitary acts on the two modes as in
`LGTLean/Realization/Bogoliubov.lean`, and on the remaining configuration as the identity. It
satisfies weak relations with every term of the Hamiltonian on the finite combinations of the
product states, and all Hamiltonians of the family are essentially self-adjoint; so it maps the
graph of one closure onto that of the other. The vertices are treated one after another.

For the Hamiltonian see `LGTLean/Models/ChargedScalar/Defs.lean`. On a chain, without magnetic terms
and with `A_v = (m/q)² + 3 x`, `B_v = (m/q)² + x`, `t = -x`, the two Hamiltonians are `eq:Hamil3`
and `eq:Hamil4` of Chanda, Zakrzewski, Lewenstein and Tagliacozzo, arXiv:1909.12657v3,
`supple_bsm_jz.tex` (lines 69–74 and 83–88). The statements on the closures, on a general lattice
and on the ground state are not taken from a source.

## Main definitions

* `LGT.ChargedScalar.splitAt` — a configuration as the part away from a vertex and the occupations
  at it.
* `LGT.ChargedScalar.onsiteEnergy` — the on-site energies.

## Main results

* `LGT.ChargedScalar.vertexIntertwines_hermitianHamiltonian` — the transformation at one vertex.
* `LGT.ChargedScalar.exists_unitary_mem_graph_closure_iff` — the unitary equivalence.
* `LGT.ChargedScalar.exists_groundState_bogoliubov` — the ground state.
* `LGT.ChargedScalar.chain_condition_iff` — the range of the parameters for a chain.
-/

open scoped lp TensorProduct InnerProductSpace
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)

/-! ### One vertex and the rest of the lattice -/

/-- A configuration as the configuration away from the vertex `v` together with the occupations
at `v`. -/
def splitAt (F : Type*) {V : Type*} [DecidableEq V] (E : Type*) (v : V) :
    Config Bool F V E ≃ (({w // w ≠ v} → Bool → ℕ) × (E → F)) × (Bool → ℕ) where
  toFun q := ((fun w ↦ q.1 w, q.2), q.1 v)
  invFun p := (fun w ↦ if h : w = v then p.2 else p.1.1 ⟨w, h⟩, p.1.2)
  left_inv q := Prod.ext (funext fun w ↦ by by_cases h : w = v <;> simp [h]) rfl
  right_inv p := Prod.ext (Prod.ext (funext fun w ↦ by simp [w.property]) rfl) (by simp)

omit [AddCommGroup F] [DecidableEq E] in
/-- Two configurations agree away from `v`. -/
theorem splitAt_fst_eq_iff (v : V) (q q' : Config Bool F V E) :
    (splitAt F E v q).1 = (splitAt F E v q').1 ↔ (∀ w ≠ v, q.1 w = q'.1 w) ∧ q.2 = q'.2 := by
  simp [splitAt, Prod.ext_iff, funext_iff]

section Fibers

variable [Finite V] [Finite E]

/-- **An operator of a vertex acts on the fibers over that vertex.** -/
theorem matterEmb_fiberMap (v : V) (K : Module.End ℂ (Fock Bool))
    (p : ({w // w ≠ v} → Bool → ℕ) × (E → F)) (x : Fock Bool) :
    (system χ u hc Λ s).matterEmb v K
        (fiberMap (splitAt F E v) (configBasis Bool F V E) Finsupp.basisSingleOne p x) =
      fiberMap (splitAt F E v) (configBasis Bool F V E) Finsupp.basisSingleOne p (K x) := by
  let n₀ : V → Bool → ℕ := ((splitAt F E v).symm (p, 0)).1
  let L : Fock Bool →ₗ[ℂ] StateSpace Bool F V E :=
    (TensorProduct.mk ℂ _ _).flip (basisVec ℂ p.2) ∘ₗ
      (PiTensorProduct.tprod ℂ).toLinearMap (fun w ↦ Finsupp.single (n₀ w) (1 : ℂ)) v
  have h1 : fiberMap (splitAt F E v) (configBasis Bool F V E) Finsupp.basisSingleOne p = L := by
    refine Finsupp.basisSingleOne.ext fun n ↦ ?_
    rw [fiberMap_basis, tensorBasisBasis_apply]
    refine congrArg (fun z ↦ PiTensorProduct.tprod ℂ z ⊗ₜ[ℂ] basisVec ℂ p.2) (funext fun w ↦ ?_)
    by_cases h : w = v
    · subst h
      simp [splitAt]
    · simp [splitAt, n₀, h]
  rw [h1]
  change LinearMap.rTensor _ (siteEnd v K)
    (PiTensorProduct.tprod ℂ (Function.update (fun w ↦ Finsupp.single (n₀ w) (1 : ℂ)) v x) ⊗ₜ[ℂ]
      basisVec ℂ p.2) = _
  rw [LinearMap.rTensor_tmul, siteEnd_tprod, Function.update_self, Function.update_idem]
  rfl

section Vertex

variable {v : V} {U : ℓ²(Bool → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ)}

/-- The weak relation `A W = W A'` for the unitary `W` that acts as `U` on the occupations of the
vertex `v`. -/
abbrev VertexIntertwines (v : V) (U : ℓ²(Bool → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ))
    (Aadj A' : Module.End ℂ (StateSpace Bool F V E)) : Prop :=
  Intertwines (toL2 (configBasis Bool F V E))
    ((amplify (splitAt F E v) U).toLinearIsometry.toLinearMap ∘ₗ toL2 (configBasis Bool F V E))
    Aadj A'

/-- A weak relation on the Fock space of two modes holds at the vertex `v` of the lattice. -/
theorem vertexIntertwines_self {A A' : Module.End ℂ (Fock Bool)}
    (h : Intertwines (fockL2 Bool) (U.toLinearIsometry.toLinearMap ∘ₗ fockL2 Bool) A A') :
    VertexIntertwines v U ((system χ u hc Λ s).matterEmb v A)
      ((system χ u hc Λ s).matterEmb v A') :=
  h.amplify _ _ _ (fun r x ↦ matterEmb_fiberMap χ u hc Λ s v A r x) fun r x ↦
    matterEmb_fiberMap χ u hc Λ s v A' r x

/-- Operators of the other vertices commute with a unitary of the occupations of `v`. -/
theorem vertexIntertwines_of_ne {w : V} (hw : w ≠ v) {A B : Module.End ℂ (Fock Bool)}
    {a a' : (Bool → ℕ) → ℂ} {σ σ' : (Bool → ℕ) → Bool → ℕ}
    (h : IsAdjointPair Finsupp.basisSingleOne A B a a' σ σ') :
    VertexIntertwines v U ((system χ u hc Λ s).matterEmb w B)
      ((system χ u hc Λ s).matterEmb w A) := by
  have h1 := GaugeSystem.isAdjointPair_tensor_matterEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
    (fun v ↦ matter c (s v)) w h
  have h2 : ∀ (τ : (Bool → ℕ) → Bool → ℕ) (k l : Config Bool F V E),
      (splitAt F E v k).1 = (splitAt F E v l).1 → k.1 w = l.1 w ∧
        (splitAt F E v (Function.update k.1 w (τ (k.1 w)), k.2)).1 =
          (splitAt F E v (Function.update l.1 w (τ (l.1 w)), l.2)).1 := fun τ k l hkl ↦ by
    rw [splitAt_fst_eq_iff] at hkl ⊢
    refine ⟨hkl.1 w hw, fun w' hw' ↦ ?_, hkl.2⟩
    by_cases h3 : w' = w
    · subst h3
      simp [hkl.1 w' hw]
    · simp [h3, hkl.1 w' hw']
  exact h1.intertwines_amplify _ _ (fun k ↦ Function.update_of_ne hw.symm _ _)
    (fun k ↦ Function.update_of_ne hw.symm _ _)
    (fun k l hkl ↦ ⟨congrArg a (h2 σ k l hkl).1, (h2 σ k l hkl).2⟩)
    fun k l hkl ↦ ⟨congrArg a' (h2 σ' k l hkl).1, (h2 σ' k l hkl).2⟩

omit [AddCommGroup F] [DecidableEq E] in
/-- Operators that change only the fluxes, by rules that depend only on them, commute with
a unitary of the occupations of a vertex. -/
theorem vertexIntertwines_flux {A B : Module.End ℂ (StateSpace Bool F V E)} {a a' : (E → F) → ℂ}
    {σ σ' : (E → F) → E → F}
    (h : IsAdjointPair (configBasis Bool F V E) A B (fun q ↦ a q.2) (fun q ↦ a' q.2)
      (fun q ↦ (q.1, σ q.2)) fun q ↦ (q.1, σ' q.2)) : VertexIntertwines v U B A := by
  refine h.intertwines_amplify _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun k l hkl ↦ ?_) fun k l hkl ↦ ?_
  all_goals
    rw [splitAt_fst_eq_iff] at hkl ⊢
    exact ⟨by simp only [hkl.2], hkl.1, by simp only [hkl.2]⟩

/-- The factor of the field at the vertex `w`: `κ` at `v`, and `1` elsewhere. -/
def vertexFactor (v : V) (κ : ℝ) (w : V) : ℝ := if w = v then κ else 1

section Bogoliubov

variable {ch sh : ℝ}
  (hU : IsBogoliubov ch sh (U.toLinearIsometry.toLinearMap ∘ₗ fockL2 Bool))
include hU

/-- The transformation of the field `φ` and of its adjoint at every vertex. -/
theorem vertexIntertwines_field (w : V) :
    VertexIntertwines v U ((system χ u hc Λ s).matterEmb w (∑ σ, create σ))
        ((vertexFactor v (ch - sh) w : ℂ) • (system χ u hc Λ s).matterEmb w (∑ σ, destroy σ)) ∧
      VertexIntertwines v U ((system χ u hc Λ s).matterEmb w (∑ σ, destroy σ))
        ((vertexFactor v (ch - sh) w : ℂ) • (system χ u hc Λ s).matterEmb w (∑ σ, create σ)) := by
  by_cases hw : w = v
  · subst hw
    rw [vertexFactor, ite_eq_left rfl, ← map_smul, ← map_smul, Fintype.sum_bool, Fintype.sum_bool]
    exact ⟨vertexIntertwines_self χ u hc Λ s hU.field,
      vertexIntertwines_self χ u hc Λ s hU.fieldAdjoint⟩
  · rw [vertexFactor, ite_eq_right hw, Complex.ofReal_one, one_smul, one_smul, map_sum, map_sum]
    exact ⟨.sum fun σ _ ↦
        vertexIntertwines_of_ne χ u hc Λ s hw (isAdjointPair_create_destroy σ).symm,
      .sum fun σ _ ↦ vertexIntertwines_of_ne χ u hc Λ s hw (isAdjointPair_create_destroy σ)⟩

/-- The transformation of the hopping term of a link, in either direction. -/
theorem vertexIntertwines_hop (e : E) (d : Bool) (x y : V) :
    VertexIntertwines v U
      ((system χ u hc Λ s).matterEmb y (∑ σ, create σ) *
        ((system χ u hc Λ s).linkEmb e (shift u !d) *
          (system χ u hc Λ s).matterEmb x (∑ σ, destroy σ)))
      (((vertexFactor v (ch - sh) x * vertexFactor v (ch - sh) y : ℝ) : ℂ) •
        ((system χ u hc Λ s).matterEmb x (∑ σ, create σ) *
          ((system χ u hc Λ s).linkEmb e (shift u d) *
            (system χ u hc Λ s).matterEmb y (∑ σ, destroy σ)))) := by
  have h1 : VertexIntertwines v U ((system χ u hc Λ s).linkEmb e (shift u !d))
      ((system χ u hc Λ s).linkEmb e (shift u d)) :=
    vertexIntertwines_flux (a := fun _ ↦ 1) (a' := fun _ ↦ 1)
      (σ := fun l ↦ Function.update l e (step u d (l e)))
      (σ' := fun l ↦ Function.update l e (step u (!d) (l e)))
      (GaugeSystem.isAdjointPair_tensor_linkEmb Λ (fun _ : E ↦ gaugeLink χ u hc)
        (fun v ↦ matter c (s v)) e (isAdjointPair_shift u d))
  convert (vertexIntertwines_field χ u hc Λ s hU x).2.mul
    (h1.mul (vertexIntertwines_field χ u hc Λ s hU y).1) using 1
  rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]
  push_cast
  rw [mul_comm (vertexFactor v (ch - sh) x : ℂ)]

end Bogoliubov

end Vertex

end Fibers

/-! ### The Hamiltonians -/

section Hamiltonian

variable {P : Type*} [Fintype P] [Fintype V] [Fintype E] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) (f : E → F → ℝ)

/-- The on-site energies `A_v (m + n + 1) + g_v(m - n)` of `m` particles and `n` antiparticles, with
an arbitrary function `g_v` of the charge. -/
def onsiteEnergy (A : V → ℝ) (g : V → ℤ → ℝ) (v : V) (m n : ℕ) : ℝ :=
  A v * (m + n + 1) + g v (m - n)

/-- The Hamiltonian as a sum of the electric, on-site, magnetic and hopping terms. -/
theorem hermitianHamiltonian_eq_sum (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ) :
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

omit [DecidableEq V] [Fintype V] in
/-- The on-site terms of a vertex in the bosonic operators. -/
theorem onsite_eq (A : V → ℝ) (g : V → ℤ → ℝ) (v : V) (r : ℝ) :
    diagEnd (fun n ↦ (onsiteEnergy A g v (n true) (n false) : ℂ)) + (r : ℂ) • pair =
      ((A v : ℂ) • (cr true * an true + an false * cr false) +
        (r : ℂ) • (cr true * cr false + an false * an true)) +
          diagEnd fun n ↦ (g v (n true - n false) : ℂ) := by
  have h1 : (diagEnd fun n ↦ (onsiteEnergy A g v (n true) (n false) : ℂ)) =
      (A v : ℂ) • (cr true * an true + an false * cr false) +
        diagEnd fun n ↦ (g v (n true - n false) : ℂ) := by
    refine Finsupp.basisSingleOne.ext fun n ↦ ?_
    rw [cr_mul_an, an_mul_cr, num, Finsupp.coe_basisSingleOne]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, diagEnd_single, ← Finsupp.single_add,
      Finsupp.smul_single, onsiteEnergy]
    congr 1
    push_cast
    simp only [smul_eq_mul]
    ring
  rw [h1, pair]
  abel

variable {A B A' B' : V → ℝ} (g : V → ℤ → ℝ) {t t' : E → ℂ} {v : V}
  {U : ℓ²(Bool → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ)} {ch sh : ℝ}

/-- **The transformation of the modes of one vertex** gives a Hamiltonian of the same form. -/
theorem vertexIntertwines_hermitianHamiltonian
    (hU : IsBogoliubov ch sh (U.toLinearIsometry.toLinearMap ∘ₗ fockL2 Bool))
    (h1 : ch ^ 2 - sh ^ 2 = 1) (hA : (ch ^ 2 + sh ^ 2) * A v - 2 * ch * sh * B v = A' v)
    (hB : (ch ^ 2 + sh ^ 2) * B v - 2 * ch * sh * A v = B' v)
    (hAw : ∀ w ≠ v, A' w = A w) (hBw : ∀ w ≠ v, B' w = B w)
    (ht : ∀ e, t' e = ((vertexFactor v (ch - sh) (Λ.src e) *
      vertexFactor v (ch - sh) (Λ.dst e) : ℝ) : ℂ) * t e) :
    VertexIntertwines v U
      (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy A g) B t)
      (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy A' g) B' t') := by
  rw [hermitianHamiltonian_eq_sum, hermitianHamiltonian_eq_sum]
  refine (((Intertwines.sum fun e _ ↦ ?_).add (.sum fun w _ ↦ ?_)).add (.sum fun p _ ↦ ?_)).add
    (.sum fun e _ ↦ ?_)
  · -- the electric energy
    refine vertexIntertwines_flux (a := fun l ↦ (f e (l e) : ℂ)) (a' := fun l ↦ (f e (l e) : ℂ))
      (σ := id) (σ' := id) ⟨fun q ↦ ?_, fun q ↦ ?_, fun q _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩,
        fun q _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩⟩ <;>
      exact (congrArg _ (tensorBasisBasis_apply q)).trans
        ((fluxOperator_tensorBasis χ u hc Λ _ e _ q.1 q.2).trans
          (congrArg _ (tensorBasisBasis_apply q).symm))
  · -- the on-site energies and the pair terms
    by_cases hw : w = v
    · subst hw
      rw [onsite_eq, onsite_eq, ← hA, ← hB]
      exact vertexIntertwines_self χ u hc Λ s ((hU.quadratic _ _).add (hU.diagEnd_charge h1 _))
    · have h2 : onsiteEnergy A' g w = onsiteEnergy A g w := by
        funext m n
        rw [onsiteEnergy, onsiteEnergy, hAw w hw]
      have h3 : IsAdjointPair (Finsupp.basisSingleOne (R := ℂ))
          (diagEnd fun n : Bool → ℕ ↦ (onsiteEnergy A g w (n true) (n false) : ℂ))
          (diagEnd fun n ↦ (onsiteEnergy A g w (n true) (n false) : ℂ))
          (fun n ↦ (onsiteEnergy A g w (n true) (n false) : ℂ))
          (fun n ↦ (onsiteEnergy A g w (n true) (n false) : ℂ)) id id :=
        ⟨fun n ↦ by simp [diagEnd_single], fun n ↦ by simp [diagEnd_single],
          fun n _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩,
          fun n _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩⟩
      have h4 := (vertexIntertwines_of_ne χ u hc Λ s (U := U) hw isAdjointPair_pair).add
        (vertexIntertwines_of_ne χ u hc Λ s hw isAdjointPair_pair.symm)
      rw [h2, hBw w hw, map_add, map_smul]
      refine (vertexIntertwines_of_ne χ u hc Λ s hw h3).add (Intertwines.ofReal_smul ?_ _)
      rw [pair, map_add]
      rw [add_comm] at h4
      exact h4
  · -- the magnetic terms
    have h2 := isAdjointPair_wilsonLoop χ u hc Λ (fun v ↦ matter c (s v)) (plaq p).2
    have h3 : VertexIntertwines v U ((system χ u hc Λ s).wilsonLoop (plaq p).2.reverse)
        ((system χ u hc Λ s).wilsonLoop (plaq p).2) :=
      vertexIntertwines_flux (a := fun _ ↦ 1) (a' := fun _ ↦ 1)
        (σ := fun l e ↦ l e + (plaq p).2.flow e • u) (σ' := fun l e ↦ l e - (plaq p).2.flow e • u)
        h2
    have h4 : VertexIntertwines v U ((system χ u hc Λ s).wilsonLoop (plaq p).2)
        ((system χ u hc Λ s).wilsonLoop (plaq p).2.reverse) :=
      vertexIntertwines_flux (a := fun _ ↦ 1) (a' := fun _ ↦ 1)
        (σ := fun l e ↦ l e - (plaq p).2.flow e • u) (σ' := fun l e ↦ l e + (plaq p).2.flow e • u)
        h2.symm
    have h5 := (h3.smul (β p)).add (h4.smul (star (β p)))
    rwa [star_star, add_comm (star (β p) • _)] at h5
  · -- the hopping terms
    have h2 := ((vertexIntertwines_hop (v := v) χ u hc Λ s hU e true (Λ.src e) (Λ.dst e)).smul
      (t e)).add ((vertexIntertwines_hop (v := v) χ u hc Λ s hU e false (Λ.dst e) (Λ.src e)).smul
        (star (t e)))
    simp only [star_star, smul_smul, Bool.not_true, Bool.not_false] at h2
    rw [add_comm (star (t e) • _)] at h2
    convert h2 using 3
    · rw [ht, mul_comm]
    · rw [ht, star_mul', Complex.star_def, Complex.conj_ofReal,
        mul_comm (vertexFactor _ _ (Λ.src e)), mul_comm]

/-- The Hamiltonian is symmetric. -/
theorem inner_hermitianHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (W : V → ℕ → ℕ → ℝ)
    (r : V → ℝ) (t : E → ℂ) (x y : StateSpace Bool F V E) :
    ⟪toL2 (configBasis Bool F V E) (hermitianHamiltonian χ u hc Λ s plaq β f W r t x),
        toL2 (configBasis Bool F V E) y⟫_ℂ =
      ⟪toL2 (configBasis Bool F V E) x,
        toL2 (configBasis Bool F V E) (hermitianHamiltonian χ u hc Λ s plaq β f W r t y)⟫_ℂ := by
  have h1 : IsAdjointPair (configBasis Bool F V E)
      (diagonalEnd (configBasis Bool F V E) fun q ↦ (diagEnergy f W q : ℂ))
      (diagonalEnd (configBasis Bool F V E) fun q ↦ (diagEnergy f W q : ℂ))
      (fun q ↦ (diagEnergy f W q : ℂ)) (fun q ↦ (diagEnergy f W q : ℂ)) id id :=
    ⟨diagonalEnd_basis _, diagonalEnd_basis _, fun q _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩,
      fun q _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩⟩
  rw [inner_toL2, inner_toL2, hermitianHamiltonian_eq, LinearMap.add_apply, LinearMap.add_apply,
    map_add, map_add, LinearMap.add_apply, h1.basisInner_apply,
    flowTerms_symm χ u hc Λ s plaq β r t hloop]

/-- **The Bogoliubov transformation of the lattice theory with a charged scalar field.** For real
`A_v` and `B_v` with `|B_v| < A_v`, the closure of the Hamiltonian with the on-site and pair terms

`A_v (n^a_v + n^b_v + 1) + g_v(n^a_v - n^b_v) + B_v (a†_v b†_v + b_v a_v)`

and the hopping amplitudes `t_e` is unitarily equivalent to the closure of the Hamiltonian without
pair terms, with `√(A_v² - B_v²)` in place of `A_v` and the hopping amplitudes
`t_e s_{src e} s_{dst e}` for `s_v = ((A_v - B_v) / (A_v + B_v))^{1/4}`. The electric energies
`f_e`, the functions `g_v`, the hopping amplitudes and the magnetic couplings are arbitrary. The
unitary preserves the flux on every link and the charge `n^a_v - n^b_v` at every vertex, and with
them the Gauss law. -/
theorem exists_unitary_mem_graph_closure_iff (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hAB : ∀ v, |B v| < A v) (t : E → ℂ) :
    ∃ W : ℓ²(Config Bool F V E, ℂ) ≃ₗᵢ[ℂ] ℓ²(Config Bool F V E, ℂ),
      (∀ x y, (x, y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (hermitianHamiltonian χ u hc Λ s plaq β f
            (onsiteEnergy (fun v ↦ √(A v ^ 2 - B v ^ 2)) g) 0 fun e ↦
              ((fieldFactor (A (Λ.src e)) (B (Λ.src e)) *
                fieldFactor (A (Λ.dst e)) (B (Λ.dst e)) : ℝ) : ℂ) * t e)).closure.graph ↔
        (W x, W y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy A g) B t)).closure.graph) ∧
      ∀ (x : ℓ²(Config Bool F V E, ℂ)) (p : Config Bool F V E), (∀ q : Config Bool F V E,
        q.2 = p.2 → (∀ v, (q.1 v true : ℤ) - q.1 v false = p.1 v true - p.1 v false) → x q = 0) →
          W x p = 0 := by
  let AS : Finset V → V → ℝ := fun S v ↦ if v ∈ S then √(A v ^ 2 - B v ^ 2) else A v
  let BS : Finset V → V → ℝ := fun S v ↦ if v ∈ S then 0 else B v
  let κ : Finset V → V → ℝ := fun S v ↦ if v ∈ S then fieldFactor (A v) (B v) else 1
  let tS : Finset V → E → ℂ := fun S e ↦ ((κ S (Λ.src e) * κ S (Λ.dst e) : ℝ) : ℂ) * t e
  have key : ∀ S : Finset V, ∃ W : ℓ²(Config Bool F V E, ℂ) ≃ₗᵢ[ℂ] ℓ²(Config Bool F V E, ℂ),
      (∀ x y, (x, y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy (AS S) g) (BS S)
            (tS S))).closure.graph ↔
        (W x, W y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy A g) B t)).closure.graph) ∧
      ∀ (x : ℓ²(Config Bool F V E, ℂ)) (p : Config Bool F V E), (∀ q : Config Bool F V E,
        q.2 = p.2 → (∀ v, (q.1 v true : ℤ) - q.1 v false = p.1 v true - p.1 v false) → x q = 0) →
          W x p = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨.refl ℂ _, fun x y ↦ ?_, fun x p h ↦ h p rfl fun _ ↦ rfl⟩
      simp [AS, BS, tS, κ]
    | insert v S hv ih =>
      obtain ⟨W, hW, hWz⟩ := ih
      obtain ⟨ch, sh, h1, h2, h3, h4⟩ := exists_bogoliubov_parameters (hAB v)
      obtain ⟨U, hU⟩ := exists_unitary_isBogoliubov h1
      have h5 : VertexIntertwines v U
          (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy (AS S) g) (BS S) (tS S))
          (hermitianHamiltonian χ u hc Λ s plaq β f (onsiteEnergy (AS (insert v S)) g)
            (BS (insert v S)) (tS (insert v S))) := by
        have h6 : ∀ w, κ (insert v S) w = vertexFactor v (ch - sh) w * κ S w := fun w ↦ by
          by_cases hw : w = v
          · subst hw
            simp [κ, hv, vertexFactor, h2]
          · simp [κ, hw, vertexFactor]
        refine vertexIntertwines_hermitianHamiltonian χ u hc Λ s plaq β f g hU h1 ?_ ?_
          (fun w hw ↦ ?_) (fun w hw ↦ ?_) fun e ↦ ?_
        · simpa [AS, BS, hv] using h3
        · simpa [AS, BS, hv] using h4
        · simp [AS, hw]
        · simp [BS, hw]
        · simp only [tS, h6]
          push_cast
          ring
      refine ⟨(amplify (splitAt F E v) U).trans W, fun x y ↦ ?_, fun x p h ↦ ?_⟩
      · refine Iff.trans ?_ (hW _ _)
        exact h5.mem_graph_iff (denseRange_toL2 _)
          (inner_hermitianHamiltonian χ u hc Λ s plaq β f hloop _ _ _)
          (inner_hermitianHamiltonian χ u hc Λ s plaq β f hloop _ _ _)
          (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f _ _ _ hloop)
          (isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f _ _ _ hloop)
      · refine hWz _ p fun q hq hqc ↦ hU.apply_eq_zero_of_forall h1 fun m hm ↦ ?_
        rw [sliceL2_apply]
        refine h _ hq fun w ↦ ?_
        rw [← hqc w]
        by_cases hw : w = v
        · subst hw
          simpa [splitAt] using hm
        · simp [splitAt, hw]
  have h1 : BS Finset.univ = 0 := funext fun v ↦ by simp [BS]
  convert key Finset.univ using 10
  · simp only [AS, tS, κ, Finset.mem_univ, ite_true, h1]

end Hamiltonian

/-! ### The ground state -/

/-- **The range of the parameters for a chain.** The condition `10 ε ≤ min(g² / 2, ω)` of
`LGT.ChargedScalar.exists_groundState_bogoliubov` for `L` links and the parameters of `eq:Hamil3` of
arXiv:1909.12657v3 (`supple_bsm_jz.tex`, lines 69–74), with `M = (m/q)²`: `g² = 2`, `A = M + 3 x`,
`B = M + x`, `|t| = x`. -/
theorem chain_condition_iff {x M L : ℝ} (hx : 0 < x) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    10 * (7 * (L * (fieldFactor (M + 3 * x) (M + x) * fieldFactor (M + 3 * x) (M + x) * x))) ≤
        min (2 / 2) √((M + 3 * x) ^ 2 - (M + x) ^ 2) ↔
      (35 * L - 2) * x ≤ M ∧ 4900 * L ^ 2 * x ^ 3 ≤ M + 2 * x := by
  have hz0 : 0 < M + 2 * x := by linarith
  have hy : 0 < √x := Real.sqrt_pos.mpr hx
  have hz : 0 < √(M + 2 * x) := Real.sqrt_pos.mpr hz0
  have hy2 : √x ^ 2 = x := Real.sq_sqrt hx.le
  have hz2 : √(M + 2 * x) ^ 2 = M + 2 * x := Real.sq_sqrt hz0.le
  have h1 : fieldFactor (M + 3 * x) (M + x) * fieldFactor (M + 3 * x) (M + x) =
      √x / √(M + 2 * x) := by
    rw [fieldFactor, Real.mul_self_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_div hx.le]
    congr 1
    field_simp
    ring
  have h2 : √((M + 3 * x) ^ 2 - (M + x) ^ 2) = 2 * √x * √(M + 2 * x) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    linear_combination -(4 * √(M + 2 * x) ^ 2) * hy2 - (4 * x) * hz2
  rw [h1, h2, le_min_iff, and_comm]
  set y := √x
  set z := √(M + 2 * x)
  have h3 : 10 * (7 * (L * (y / z * x))) = 70 * L * y ^ 3 / z := by
    rw [← hy2]
    ring
  rw [h3, div_le_iff₀ hz, div_le_iff₀ hz]
  refine and_congr ?_ ?_
  · have h4 : 2 * y * z * z - 70 * L * y ^ 3 = 2 * y * (M - (35 * L - 2) * x) := by
      linear_combination (2 * y) * hz2 - 70 * L * y * hy2
    rw [← sub_nonneg, h4, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]
  · have h5 : (70 * L * y ^ 3) ^ 2 = 4900 * L ^ 2 * x ^ 3 := by
      rw [← hy2]
      ring
    rw [div_self two_ne_zero, one_mul, ← h5, ← hz2]
    exact (pow_le_pow_iff_left₀ (by positivity) hz.le two_ne_zero).symm

section GroundState

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (β : P → ℂ) {A B : V → ℝ} (g : V → ℤ → ℝ) (t : E → ℂ) {g2 Δ : ℝ}

/-- **The ground state with a charged scalar field with mass and kinetic energy.** The untruncated
`U(1)` theory on a finite lattice without loops at a vertex, with the on-site and pair terms

`A_v (n^a_v + n^b_v + 1) + g_v(n^a_v - n^b_v) + B_v (a†_v b†_v + b_v a_v)`, `|B_v| < A_v`,

where `g_v` is least at charge `0`. Let `ω_v = √(A_v² - B_v²)`,
`s_v = ((A_v - B_v) / (A_v + B_v))^{1/4}`, and let `Δ ≤ g² / 2`, `Δ ≤ ω_v` and `10 ε ≤ Δ` for

`ε = 7 Σ_e s_{src e} s_{dst e} |t_e| + 2 Σ_p |β_p|`.

Then the closure of the Hamiltonian has a ground state, unique up to a factor; all other eigenvalues
are at least `Σ_v (ω_v + g_v(0)) + Δ - 2 ε`; and the ground state energy is given by second-order
perturbation theory in the transformed Hamiltonian, up to `200 ε³ / Δ²`. The pair amplitudes `B_v`
need not be small compared to `A_v`; they do not occur in `ε` except through `s_v`.

**The Hamiltonian of the source.** Equation `eq:Hamil3` of arXiv:1909.12657v3 (`supple_bsm_jz.tex`,
lines 69–74) is the case `g² = 2`, `A = (m/q)² + 3 x`, `B = (m/q)² + x`, `t = -x`, `g_v = 0` of a
chain, without magnetic terms. Then `|B| < A` for all `x > 0`, and
`ω = 2 (x ((m/q)² + 2 x))^{1/2}`, `s² x = x^{3/2} / ((m/q)² + 2 x)^{1/2}` as in `eq:Hamil4`. For a
chain with `L` links the conditions, with the largest `Δ = min(1, ω)`, are

`(35 L - 2) x ≤ (m/q)²` and `4900 L² x³ ≤ (m/q)² + 2 x`

(`LGT.ChargedScalar.chain_condition_iff`). The second follows from the first if `140 L x² ≤ 1`. So
for given `L` and `x` the theorem covers all sufficiently large masses, `(m/q)² ≥ 35 L x` for small
`x`. It does not cover `m = 0`, nor, at a fixed mass, a long chain or the limit `x → ∞` of
vanishing lattice spacing. -/
theorem exists_groundState_bogoliubov (c : G →* ℂˣ) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hAB : ∀ v, |B v| < A v) (hg : ∀ v k, g v 0 ≤ g v k) (hΔ : 0 < Δ) (hΔg : Δ ≤ g2 / 2)
    (hΔA : ∀ v, Δ ≤ √(A v ^ 2 - B v ^ 2)) {ε : ℝ}
    (hε : ε = 7 * ∑ e, fieldFactor (A (Λ.src e)) (B (Λ.src e)) *
      fieldFactor (A (Λ.dst e)) (B (Λ.dst e)) * ‖t e‖ + 2 * ∑ p, ‖β p‖)
    (hv : 10 * ε ≤ Δ)
    (hinj : Function.Injective
      (Sum.elim (fun p ↦ (plaq p).2.flow) fun p ↦ -(plaq p).2.flow : P ⊕ P → E → ℤ))
    (hne : ∀ p, (plaq p).2.flow ≠ 0) :
    ∃ (ε₀ : ℝ) (x₀ : ℓ²(Config Bool ℤ V E, ℂ)), ‖x₀‖ = 1 ∧
      (x₀, (ε₀ : ℂ) • x₀) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
        (hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
          (u1Electric g2) (onsiteEnergy A g) B t)).closure.graph ∧
      (∀ (z : ℂ) (x : ℓ²(Config Bool ℤ V E, ℂ)), x ≠ 0 →
        (x, z • x) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
          (hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
            (u1Electric g2) (onsiteEnergy A g) B t)).closure.graph →
          z.im = 0 ∧ (z = ε₀ ∧ x ∈ Submodule.span ℂ {x₀} ∨
            ∑ v, (√(A v ^ 2 - B v ^ 2) + g v 0) + Δ - 2 * ε ≤ z.re)) ∧
      |ε₀ - secondOrderEnergy Λ plaq β (onsiteEnergy (fun v ↦ √(A v ^ 2 - B v ^ 2)) g) 0
        (fun e ↦ ((fieldFactor (A (Λ.src e)) (B (Λ.src e)) *
          fieldFactor (A (Λ.dst e)) (B (Λ.dst e)) : ℝ) : ℂ) * t e) g2| ≤ 200 * ε ^ 3 / Δ ^ 2 := by
  obtain ⟨W, hW, -⟩ := exists_unitary_mem_graph_closure_iff (integerPairing c) 1
    (integerPairing_one c) Λ s plaq β (u1Electric g2) g hloop hAB t
  set ω : V → ℕ → ℕ → ℝ := onsiteEnergy (fun v ↦ √(A v ^ 2 - B v ^ 2)) g with hω
  set t' : E → ℂ := fun e ↦ ((fieldFactor (A (Λ.src e)) (B (Λ.src e)) *
    fieldFactor (A (Λ.dst e)) (B (Λ.dst e)) : ℝ) : ℂ) * t e with ht'
  have h1 : 7 * ∑ e, ‖t' e‖ + 2 * ∑ v, |(0 : V → ℝ) v| + 2 * ∑ p, ‖β p‖ = ε := by
    have h2 : ∀ e, ‖t' e‖ = fieldFactor (A (Λ.src e)) (B (Λ.src e)) *
        fieldFactor (A (Λ.dst e)) (B (Λ.dst e)) * ‖t e‖ := fun e ↦ by
      rw [ht', norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (fieldFactor_nonneg _ _) (fieldFactor_nonneg _ _))]
    simp [h2, hε]
  have hω0 : ∀ v, ω v 0 0 = √(A v ^ 2 - B v ^ 2) + g v 0 := fun v ↦ by simp [hω, onsiteEnergy]
  have hω1 : ∀ v (m n : ℕ), ω v 0 0 + Δ * (m + n) ≤ ω v m n := fun v m n ↦ by
    have h2 := mul_le_mul_of_nonneg_right (hΔA v) (by positivity : (0 : ℝ) ≤ m + n)
    have h3 := hg v (m - n)
    rw [hω0, hω, onsiteEnergy]
    linarith
  obtain ⟨-, ε₀, x₀, h2, h3, h4, h5⟩ := exists_groundState_u1 Λ s plaq β 0 t' c hloop hΔ hΔg le_rfl
    hω1 (by rw [h1]; exact hv) hinj hne
  have h6 : 2 * ∑ e, ‖t' e‖ + ∑ v, |(0 : V → ℝ) v| < Δ := by
    have h7 : 0 ≤ ∑ e, ‖t' e‖ := by positivity
    have h8 : 0 ≤ ∑ p, ‖β p‖ := by positivity
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero] at h1 ⊢
    linarith
  rw [hilbertHamiltonian_eq_closure (integerPairing c) 1 (integerPairing_one c) Λ s plaq β 0 t'
    hloop (fun e l ↦ by simp only [u1Electric, Int.cast_zero]; nlinarith [sq_nonneg (l : ℝ)])
    hΔ hω1 h6] at h3 h4
  rw [h1] at h4 h5
  simp only [hω0] at h4
  refine ⟨ε₀, W x₀, by rw [W.norm_map, h2], ?_, fun z x hx0 hx ↦ ?_, h5⟩
  · rw [← map_smul]
    exact (hW _ _).mp h3
  · have h7 : (W.symm x, z • W.symm x) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
        (hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β
          (u1Electric g2) ω 0 t')).closure.graph := by
      refine (hW _ _).mpr ?_
      rwa [map_smul, W.apply_symm_apply]
    obtain ⟨h8, h9⟩ := h4 z (W.symm x) (by simpa using hx0) h7
    refine ⟨h8, h9.imp_left fun h10 ↦ ⟨h10.1, ?_⟩⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h10.2
    exact Submodule.mem_span_singleton.mpr ⟨a, by rw [← map_smul, ha, W.apply_symm_apply]⟩

end GroundState

end ChargedScalar

end LGT

end
