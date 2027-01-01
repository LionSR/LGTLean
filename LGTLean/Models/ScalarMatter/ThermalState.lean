/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Reduction.Thermal.RegisterAreaLaw

/-!
# Lattice gauge theory with compact scalar matter, and its thermal states

The Kogut–Susskind Hamiltonian of an abelian lattice gauge theory with `F` flavours of compact
scalar matter, on an arbitrary finite lattice, in the basis of the electric fluxes `E_e` of the
links and of the charges `n_{v,f}` of the matter at the vertices:

`H = ∑_e φ(E_e) + ∑_{v,f} φ_f(n_{v,f}) - c ∑_p (U_p + h.c.)
  - ∑_{e,f} (t_f Φ†_{src e,f} U_e Φ_{dst e,f} + h.c.)`.

`U_p` changes the flux around the plaquette `p` by one, and the hopping term moves a unit of charge
along the link `e` and changes its flux. The fluxes and the charges are elements of a commutative
ring `G`: `ℤ` for `U(1)`, where the matter is the phase of a Higgs field of fixed length, and `ℤ_N`
for the gauge group `ℤ_N`. They are restricted to a finite set `R`; for `G = ℤ_N` this can be the
whole group. With no flavours, `F = ∅`, this is the pure gauge theory.

* `LGT.ScalarMatter.interaction`: the Hamiltonian as a sum of local terms.
* `LGT.ScalarMatter.isPhysical_gaussLaw_iff`: Gauss' law `div E = q + ∑_f n_f`.
* `LGT.ScalarMatter.thermalState_eq`: the thermal state is `P e^{-β H} / Tr (P e^{-β H})` with the
  projection `P` on the configurations that obey Gauss' law.
* `LGT.ScalarMatter.regionMutualInformation_le_log_card`: **the area law for a finite gauge group**,
  for every region, coupling and temperature.

The electric energy and the hopping term are those of arXiv:1503.02312, `eq:abKS`, with a compact
scalar in place of the fermions. The area law for the mutual information of thermal states of spin
systems is due to Wolf, Verstraete, Hastings and Cirac, arXiv:0704.3906; the version with Gauss' law
is the library's own.
-/

open scoped Matrix.Norms.L2Operator
open Matrix ManyBody

noncomputable section

namespace LGT

open FluxTail Thermal

namespace ScalarMatter

variable {V E P F G : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [Fintype F] [DecidableEq F] [CommRing G] [DecidableEq G]

/-- **The coefficients of Gauss' law**: `1` for the links that start at `u`, `-1` for those that end
at `u`, and `-1` for the matter at `u`. -/
def incidence (Λ : Lattice V E) (u : V) : E ⊕ V × F → ℤ
  | .inl e => (if Λ.src e = u then 1 else 0) - if Λ.dst e = u then 1 else 0
  | .inr x => if x.1 = u then -1 else 0

/-- **The change of the fluxes and charges** by a plaquette operator, and by the hopping of the
flavour `f` along the link `e`. -/
def shift (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) : P ⊕ E × F → E ⊕ V × F → G
  | .inl p, .inl e => ((plaq p).2.flow e : ℤ)
  | .inl _, .inr _ => 0
  | .inr k, .inl e => if e = k.1 then 1 else 0
  | .inr k, .inr x => if x.2 = k.2 then
      (if Λ.src k.1 = x.1 then 1 else 0) - if Λ.dst k.1 = x.1 then 1 else 0 else 0

/-- The coefficients of the plaquette operators and of the hopping terms. -/
def coefficient (c : ℝ) (t : F → ℂ) : P ⊕ E × F → ℂ :=
  Sum.elim (fun _ ↦ ((-c : ℝ) : ℂ)) fun k ↦ -t k.2

/-- The links and matter sites of a plaquette or of a hopping term. -/
def support (G : Type*) [CommRing G] [DecidableEq G] (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (k : P ⊕ E × F) : Finset (E ⊕ V × F) :=
  Finset.univ.filter fun s ↦ shift (G := G) Λ plaq k s ≠ 0

variable (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (R : Finset G)
  (φ : E ⊕ V × F → G → ℝ) (c : ℝ) (t : F → ℂ)

/-- **The Hamiltonian** as a sum of local terms, with the fluxes and charges in `R`. -/
def interaction : ManyBody.Interaction (fun _ : E ⊕ V × F ↦ R)
    (Sum.elim (fun s ↦ {s}) (support G Λ plaq) : (E ⊕ V × F) ⊕ (P ⊕ E × F) → _) :=
  shiftInteraction R φ (a := fun k _ ↦ coefficient c t k) (w := shift Λ plaq) (fun _ _ _ _ ↦ rfl)
    fun _ s hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩

/-- **Gauss' law** with the static charges `q`. -/
def gaussLaw (F : Type*) [Fintype F] [DecidableEq F] (q : V → G) :
    GaussLaw (fun _ : E ⊕ V × F ↦ R) V G := incidenceLaw R (incidence Λ) q

variable {Λ R}

omit [DecidableEq E] [DecidableEq F] [DecidableEq G] in
theorem sum_incidence (l : E ⊕ V × F → G) (v : V) :
    ∑ s, incidence Λ v s • l s = Λ.divergence (fun e ↦ l (.inl e)) v - ∑ f, l (.inr (v, f)) := by
  rw [Fintype.sum_sum_type, Lattice.divergence, sub_eq_add_neg _ (∑ f, l (.inr (v, f))),
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [incidence]
    split_ifs <;> simp
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · simp [incidence]
    · intro u _ hu
      exact Finset.sum_eq_zero fun f _ ↦ by simp [incidence, hu]
    · simp

omit [DecidableEq E] [DecidableEq G] in
/-- **Gauss' law**: the divergence of the flux is the static charge plus the charge of the
matter. -/
theorem isPhysical_gaussLaw_iff {q : V → G} {l : E ⊕ V × F → R} :
    (gaussLaw Λ R F q).IsPhysical l ↔
      ∀ v, Λ.divergence (fun e ↦ (l (.inl e) : G)) v = q v + ∑ f, (l (.inr (v, f)) : G) := by
  refine isPhysical_incidenceLaw.trans (forall_congr' fun v ↦ ?_)
  rw [sum_incidence (fun s ↦ (l s : G)) v, sub_eq_iff_eq_add]

omit [Fintype P] [DecidableEq G] in
/-- **The terms of the Hamiltonian conserve Gauss' law.** -/
theorem sum_incidence_shift (k : P ⊕ E × F) (v : V) :
    ∑ s, incidence Λ v s • shift (G := G) Λ plaq k s = 0 := by
  rw [sum_incidence]
  rcases k with p | k
  · simp only [shift, Finset.sum_const_zero, sub_zero]
    have h := (plaq p).2.divergence_flow_loop v
    rw [Lattice.divergence] at h ⊢
    have h' := congrArg (Int.cast : ℤ → G) h
    push_cast at h'
    simpa using h'
  · have h (P : E → Prop) [DecidablePred P] :
        (∑ e, if P e then (if e = k.1 then (1 : G) else 0) else 0) = if P k.1 then 1 else 0 := by
      rw [Finset.sum_eq_single k.1 (fun e _ he ↦ by simp [he]) (by simp)]
      simp
    rw [Lattice.divergence]
    simp [shift, h]

theorem isHermitian_hamiltonian :
    (interaction Λ plaq R φ c t).hamiltonian.IsHermitian :=
  isHermitian_hamiltonian_shiftInteraction _ _

/-- **The thermal state** `P e^{-β H} / Tr (P e^{-β H})` of the lattice gauge theory with the static
charges `q`. -/
def thermalState (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) (R : Finset G)
    (φ : E ⊕ V × F → G → ℝ) (c : ℝ) (t : F → ℂ) (q : V → G) (β : ℝ) :
    Matrix (E ⊕ V × F → R) (E ⊕ V × F → R) ℂ :=
  (gaussLaw Λ R F q).thermalState (β • (interaction Λ plaq R φ c t).hamiltonian)

/-- The thermal state is the Gibbs state `e^{-β H}` projected on the configurations that obey Gauss'
law, and normalized. -/
theorem thermalState_eq (q : V → G) (β : ℝ) :
    thermalState Λ plaq R φ c t q β =
      ((diagonal fun l ↦ if (gaussLaw Λ R F q).IsPhysical l then 1 else 0) *
          NormedSpace.exp (-(β • (interaction Λ plaq R φ c t).hamiltonian))).trace⁻¹ •
        ((diagonal fun l ↦ if (gaussLaw Λ R F q).IsPhysical l then 1 else 0) *
          NormedSpace.exp (-(β • (interaction Λ plaq R φ c t).hamiltonian))) := by
  refine constrainedGibbs_eq fun l l' h ↦ ?_
  have h1 : (interaction Λ plaq R φ c t).hamiltonian l l' ≠ 0 := fun h0 ↦ h (by
    rw [Matrix.smul_apply, h0, smul_zero])
  have h2 := eq_of_hamiltonian_shiftInteraction_ne_zero
    (σ := fun x : E ⊕ V × F → G ↦ fun v ↦ ∑ s, incidence Λ v s • x s) _ _ (fun k x _ ↦ by
      funext v
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, sum_incidence_shift, add_zero]) h1
  exact forall_congr' fun v ↦ by
    have := congrFun h2 v
    exact ⟨fun h ↦ this.symm.trans h, fun h ↦ this.trans h⟩

/-- **The area law for a finite gauge group**: for every region `D` of links and matter sites, every
coupling and every temperature, the mutual information of `D` and its complement in the thermal
state is at most `log |G|` for every vertex of the boundary plus `4 β` times the coefficients of the
plaquettes and of the hopping terms across the boundary. -/
theorem regionMutualInformation_le_log_card [Fintype G] {q : V → G}
    (hq : ∃ l, (gaussLaw Λ R F q).IsPhysical l) {β : ℝ} (hβ : 0 ≤ β) (D : Finset (E ⊕ V × F)) :
    regionMutualInformation (thermalState Λ plaq R φ c t q β) D ≤
      ((gaussLaw Λ R F q).boundary D).card * Real.log (Fintype.card G) +
        4 * β * ∑ k ∈ crossingTerms (support G Λ plaq) D, ‖coefficient c t k‖ := by
  refine (GaussLaw.regionMutualInformation_le_card_mul_log (interaction Λ plaq R φ c t) hq
    (isHermitian_hamiltonian plaq φ c t) β D).trans (add_le_add_right ?_ _)
  rw [abs_of_nonneg hβ]
  have h := mul_le_mul_of_nonneg_left (sum_norm_crossingTerms_le (R := R) (φ := φ)
    (a := fun k _ ↦ coefficient c t k) (w := shift Λ plaq) (p := support G Λ plaq)
    (fun _ _ _ _ ↦ rfl) (fun _ s hs ↦ Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)
    (fun _ _ ↦ le_rfl) D) (by positivity : 0 ≤ 2 * β)
  exact h.trans_eq (by ring)

end ScalarMatter

end LGT
