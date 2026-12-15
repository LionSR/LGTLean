/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionElimination
import LGTLean.Models.FluxMatter.SignedMatterRemoval
import LGTLean.Reduction.FermionElimination.SpinRepresentation

/-!
# Removal of fermionic matter: from the fermions to the gauge field alone

Zohar and Cirac remove staggered fermionic matter from an abelian lattice gauge theory in two
steps (arXiv:1905.00652v2, lines 404–434). The first step, the fermion elimination of
arXiv:1805.05347 (`LGT.FluxMatter.globalConj_fermionicHamiltonian`), leaves a Hamiltonian in the
hard-core bosons `η = c ψ`; these are represented by spins on the gauge-invariant states, the
auxiliary mode `c` being removed by a local Jordan–Wigner map and the rotation `W̃`
(arXiv:1805.05347, lines 617–645). This gives the hard-core Hamiltonian `H'` with the sign
factors `ξ`, functions of the electric fields, to which the second step, the removal of the
hard-core matter (`LGT.FluxMatter.conj_matterRemoval_signedHamiltonian_comp_embedEmpty`),
applies.

**The representation.** `LGT.FluxMatter.etaRep` is the representation of
`LGT.GaugeSystem.etaRep` for this model: an injective linear map from the operators of the
hard-core model to the algebra of the fermion elimination, in the vacuum of the modes of type II,
sending `σ^±_x` to `η†_x`, `η_x` and fixing the link operators. The transformed fermionic
Hamiltonian acts on its image as the hard-core Hamiltonian
`H' = Σ_e f_e(E_e) + Σ_v m_v n_v + Σ_p β_p c_p ξ_p W_p
  + Σ_e (-i t_e) ξ_e σ⁺ U_e σ⁻ + Σ_e (i t'_e) ξ_e σ⁺ U_e† σ⁻` acts on the operators
(`LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep`), where `ξ_e` is the product of the
operators `P = e^{iπE}` over the links of `LGT.FermionElimination.LinkOrder.xiLinks e`.

**The composite.** For integer flux (`U(1)`), `P_ℓ` is the function `(-1)^{l_ℓ}` of the flux, so
`ξ_e` and `ξ_p` are functions of the fluxes, `H'` is the Hamiltonian of
`LGT.FluxMatter.signedHamiltonian_comp_embedFlux`, and the removal of the matter applies:
`LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep_matterRemoval` states that the
transformed fermionic Hamiltonian acts on the image of the injective map
`b ↦ K((𝒰_B⁻¹ W₀ b) ⊗ ω)` as the Hamiltonian of the gauge field alone, with the sign factors
inserted, acts on `b`.

**Scope restriction (one mode per vertex):** the representation is constructed for one
fermionic mode per vertex, the abelian case of the source; see
`docs/paper-gaps/zc19_fermion_hardcore_representation.tex`.

Sources: Zohar and Cirac, arXiv:1805.05347, lines 275–302 and 617–645; arXiv:1905.00652v2,
lines 404–434 (staggered fermionic matter) and lines 383–400 (the hard-core case).

## Main definitions

* `LGT.FluxMatter.etaRep` — the representation of the spins by the hard-core bosons `η`.
* `LGT.FluxMatter.signOp` — the product of the operators `P` over a list of links.

## Main results

* `LGT.FluxMatter.etaRep_injective` — the representation is faithful.
* `LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep` — the output of the fermion
  elimination is the hard-core Hamiltonian `H'`.
* `LGT.FluxMatter.signOp_eq_fluxDiag` — for integer flux the sign factors are functions of the
  fluxes.
* `LGT.FluxMatter.globalConj_fermionicHamiltonian_mul_etaRep_matterRemoval` — both steps
  composed: from the fermionic Hamiltonian to the Hamiltonian of the gauge field alone.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FermionElimination

section General

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* ℂˣ)
  (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c) {V E : Type*}
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ) [LinearOrder V] [Fintype V] [Fintype E]

/-- **The representation of the spins by the hard-core bosons `η`** for abelian lattice gauge
theory with one fermion per vertex: `a ↦ K (a ⊗ ω)` of `LGT.GaugeSystem.etaRep`, with `σ^±` the
operators of the two-state sites. Source: arXiv:1805.05347, lines 617–645. -/
abbrev etaRep (O : LinkOrder Λ) :
    Module.End ℂ (StateSpace ℂ F V E) →ₗ[ℂ] AuxAlgebra (Module.End ℂ (StateSpace ℂ F V E)) V E :=
  (system χ u hc Λ s).etaRep τ O (fun v ↦ isJWString_parity c (s v)) (fun v ↦ isCAR c (s v))

/-- **The representation is faithful.** -/
theorem etaRep_injective (O : LinkOrder Λ) : Function.Injective (etaRep χ u hc Λ s O) :=
  GaugeSystem.etaRep_injective _ _ _

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The number operator of a two-state site is `σ^+ σ^-`. -/
theorem number_eq_create_mul_annihilate : number ℂ = create ℂ * annihilate ℂ :=
  ext_site fun o ↦ by cases o <;> simp [number_single]

variable (z : G)

/-- **The sign operator of a list of links**: the product of the operators `P_ℓ`, the left
translations by `z`, over the links of the list. For the list `xiLinks e` it is the sign factor
`ξ_e` of `Urtrans`. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
def signOp (ls : List E) : Module.End ℂ (StateSpace ℂ F V E) :=
  (ls.map fun ℓ ↦ (system χ u hc Λ s).linkEmb ℓ (((system χ u hc Λ s).link ℓ).left z)).prod

omit [Fintype V] [Fintype E] in
theorem commute_signOp_matterEmb (ls : List E) (v : V) (b : Module.End ℂ (Bool →₀ ℂ)) :
    Commute (signOp χ u hc Λ s z ls) ((system χ u hc Λ s).matterEmb v b) :=
  Commute.list_prod_left _ _ fun _ hx ↦ by
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.1 hx
    exact (system χ u hc Λ s).link_matter_commute ℓ v _ b

theorem physEmb_signOp (O : LinkOrder Λ) (hz : z * z = 1) (ls : List E) :
    physEmb _ V E (signOp χ u hc Λ s z ls) =
      (ls.map (eliminationSetup χ u hc Λ s O hz).P).prod := by
  rw [signOp, map_list_prod, List.map_map]
  rfl

variable {Λ} in
omit [Fintype V] [Fintype E] in
theorem commute_wilsonLoop_matterEmb {x : V} (p : Λ.Path x x) (v : V)
    (b : Module.End ℂ (Bool →₀ ℂ)) :
    Commute ((system χ u hc Λ s).wilsonLoop p) ((system χ u hc Λ s).matterEmb v b) :=
  (Commute.sum_right _ _ _ fun i _ ↦
    (system χ u hc Λ s).commute_matterEmb_wilsonLine v b p i i).symm

variable {P : Type*} [Fintype P]

/-- **The output of the fermion elimination is the hard-core Hamiltonian.** For an element `z`
of order two with `c(z) = -1` and any order of the links, the transformed fermionic Hamiltonian
acts on the image of the representation `a ↦ K (a ⊗ ω)` as the hard-core Hamiltonian
`H' = Σ_e f_e(E_e) + Σ_v m_v n_v + Σ_p β_p c_p ξ_p W_p
  + Σ_e (-i t_e) ξ_e σ⁺_{src e} U_e σ⁻_{dst e} + Σ_e (i t'_e) ξ_e σ⁺_{dst e} U_e† σ⁻_{src e}`
acts on `𝒜` by left multiplication: `𝒰 H 𝒰† K(a ⊗ ω) = K((H' a) ⊗ ω)`. Here `c_p` is the
coefficient of the plaquette and `ξ_e`, `ξ_p` are the sign operators. Source:
arXiv:1805.05347, lines 275–302 and 617–645; arXiv:1905.00652v2, lines 420–432 (`H'`). -/
theorem globalConj_fermionicHamiltonian_mul_etaRep (O : LinkOrder Λ) (hcz : c z = -1)
    (hz : z * z = 1) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℂ)
    (m : V → ℂ) (t t' : E → ℂ) (a : Module.End ℂ (StateSpace ℂ F V E)) :
    (eliminationSetup χ u hc Λ s O hz).globalConj
        (physEmb _ V E (fermionicHamiltonian χ u hc Λ s plaq β f m t t')) *
        etaRep χ u hc Λ s O a =
      etaRep χ u hc Λ s O
        ((∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator (f e)) +
          (∑ v, (system χ u hc Λ s).matterEmb v (m v • number ℂ) +
            (∑ p, (β p * O.pathCoeff (plaq p).2) •
                (signOp χ u hc Λ s z ((plaq p).2.linkList.flatMap O.xiLinks) *
                  (system χ u hc Λ s).wilsonLoop (plaq p).2) +
              (∑ e, (t e * -Complex.I) • (signOp χ u hc Λ s z (O.xiLinks e) *
                  (system χ u hc Λ s).hopping
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
                ∑ e, (t' e * Complex.I) • (signOp χ u hc Λ s z (O.xiLinks e) *
                  (system χ u hc Λ s).hopping
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) * a) := by
  have hD : charRep c z = -1 := by
    ext
    simp [charRep, hcz]
  have hm : ∀ v, Commute (τ v) ((couplings χ u hc Λ s plaq β f m t t').mass v) := fun v ↦
    (commute_parity_number (𝕜 := ℂ)).smul_right (m v)
  have hJW : ∀ v, ((system χ u hc Λ s).matter v).IsJWString (τ v) :=
    fun v ↦ isJWString_parity c (s v)
  have hCAR : ∀ v, ((system χ u hc Λ s).matter v).IsCAR := fun v ↦ isCAR c (s v)
  have h := (system χ u hc Λ s).globalConj_fermionicHamiltonian_mul_etaRep (O := O) hJW hCAR z
    hz hD (couplings χ u hc Λ s plaq β f m t t') hm a
  rw [fermionicHamiltonian]
  refine h.trans ?_
  simp only [couplings, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, Setup.pathXi_forward,
    Setup.pathXi_backward]
  have hlink : ∀ (e : E) (X : Module.End ℂ (F →₀ ℂ)) (b : Module.End ℂ (StateSpace ℂ F V E)),
      physEmb _ V E ((system χ u hc Λ s).linkEmb e X) * etaRep χ u hc Λ s O b =
        etaRep χ u hc Λ s O ((system χ u hc Λ s).linkEmb e X * b) := fun e X b ↦
    (system χ u hc Λ s).physEmb_mul_etaRep hJW hCAR
      (fun v B ↦ (system χ u hc Λ s).link_matter_commute e v X B) b
  simp only [add_mul, Finset.sum_mul, map_add, map_sum, smul_mul_assoc, map_smul]
  congr 1
  · exact Finset.sum_congr rfl fun e _ ↦ hlink e _ a
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [number_eq_create_mul_annihilate, map_mul]
    congr 1
    exact (system χ u hc Λ s).physEmb_number_mul_etaRep hJW hCAR v a
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [Setup.pathXi, ← physEmb_signOp χ u hc Λ s z O hz, ← map_mul, mul_assoc]
    exact (system χ u hc Λ s).physEmb_mul_etaRep hJW hCAR (fun v B ↦
      (commute_signOp_matterEmb χ u hc Λ s z _ v B).mul_left
        (commute_wilsonLoop_matterEmb χ u hc s _ v B)) a
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    rw [← physEmb_signOp χ u hc Λ s z O hz, mul_assoc,
      GaugeSystem.etaHopping_mul_etaRep, mul_assoc]
    exact (system χ u hc Λ s).physEmb_mul_etaRep hJW hCAR (fun v B ↦
      commute_signOp_matterEmb χ u hc Λ s z _ v B) _
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    rw [← physEmb_signOp χ u hc Λ s z O hz, mul_assoc,
      GaugeSystem.etaHopping_mul_etaRep, mul_assoc]
    exact (system χ u hc Λ s).physEmb_mul_etaRep hJW hCAR (fun v B ↦
      commute_signOp_matterEmb χ u hc Λ s z _ v B) _

end General

section Integer

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E]
  (Λ : Lattice V E) (s : V → ℤ) [LinearOrder V] [Fintype V] [Fintype E] {z : G}

/-- For integer flux the left translation by an element `z` with `c(z) = -1` multiplies the
flux `k` by `(-1)^k`: `P = e^{iπE}`. Source: arXiv:1805.05347, line 144 and appendix A. -/
theorem fluxChar_integerPairing_inv (hcz : c z = -1) (k : ℤ) :
    fluxChar (integerPairing c) z⁻¹ k = (-1 : ℂ) ^ k := by
  simp [fluxChar, integerPairing, hcz]

/-- **For integer flux the sign operators are functions of the fluxes**: the product of the
operators `P_ℓ` over a list of links is the diagonal operator `Π_ℓ (-1)^{l_ℓ}`. Source:
arXiv:1805.05347, `sgnfactors` (lines 244–255); arXiv:1905.00652v2, lines 432–434 ("functions
of the electric field"). -/
theorem signOp_eq_fluxDiag (hcz : c z = -1) (ls : List E) :
    signOp (integerPairing c) 1 (integerPairing_one c) Λ s z ls =
      fluxDiag ℂ V fun l ↦ (ls.map fun ℓ ↦ (-1 : ℂ) ^ l ℓ).prod := by
  induction ls with
  | nil =>
    refine eq_tensorDiag_of_tensorBasis _ _ fun m l ↦ ?_
    simp [signOp]
  | cons x ls ih =>
    refine eq_tensorDiag_of_tensorBasis _ _ fun m l ↦ ?_
    rw [signOp, List.map_cons, List.prod_cons, ← signOp, Module.End.mul_apply, ih,
      tensorDiag_tensorBasis, map_smul,
      linkEmb_tensorBasis _ _ _ Λ s x _ m l (l x) ((-1 : ℂ) ^ l x) (by
        change diagEnd (fluxChar (integerPairing c) z⁻¹) _ = _
        rw [diagEnd_single, mul_one, fluxChar_integerPairing_inv c hcz]),
      Function.update_eq_self, smul_smul]
    simp only [List.map_cons, List.prod_cons, mul_comm]

omit [DecidableEq E] in
/-- `𝒰⁻¹ W₀ = W'`: the states with no particle go back to the Gauss-law states. -/
theorem matterRemoval_symm_comp_embedEmpty :
    (matterRemoval ℂ Λ s).symm.toLinearMap ∘ₗ embedEmpty ℂ Λ s = embedFlux ℂ Λ s := by
  rw [← matterRemoval_comp_embedFlux, ← LinearMap.comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.id_comp]

/-- **The composite representation is faithful**: `b ↦ K((𝒰⁻¹ W₀ b) ⊗ ω)` is injective on the
linear maps into the states of the gauge field alone. -/
theorem etaRep_matterRemoval_injective (O : LinkOrder Λ) :
    Function.Injective fun b : StateSpace ℂ ℤ V E →ₗ[ℂ] (AdmissibleFlux Λ s →₀ ℂ) ↦
      etaRep (integerPairing c) 1 (integerPairing_one c) Λ s O
        ((matterRemoval ℂ Λ s).symm.toLinearMap ∘ₗ embedEmpty ℂ Λ s ∘ₗ b) := by
  intro b b' h
  have h' := etaRep_injective _ _ _ Λ s O h
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, matterRemoval_symm_comp_embedEmpty] at h'
  exact LinearMap.ext fun φ ↦ embedFlux_injective (LinearMap.congr_fun h' φ)

variable {P : Type*} [Fintype P]

/-- **From the fermions to the gauge field alone**: both steps of Zohar and Cirac composed. For
`U(1)` with one staggered fermion per vertex, an element `z` of order two with `c(z) = -1`, any
order of the links and a lattice without loops, the transformed fermionic Hamiltonian
`𝒰_A H 𝒰_A†` of the fermion elimination acts on the states `K((𝒰_B⁻¹ W₀ b) ⊗ ω)` (the
representation of the spins by the `η`, applied after undoing the removal of the matter) as the
Hamiltonian `H''` of the gauge field alone acts on `b`:
`𝒰_A H 𝒰_A† K((𝒰_B⁻¹ W₀ b) ⊗ ω) = K((𝒰_B⁻¹ W₀ H'' b) ⊗ ω)`. Here `H''` is
`LGT.FluxMatter.conj_matterRemoval_signedHamiltonian_comp_embedEmpty` with the plaquette
couplings `β_p c_p`, the hopping amplitudes `-i t_e` and `i t'_e`, and the sign factors
`ξ_e(l) = Π_{ℓ ∈ xiLinks e} (-1)^{l_ℓ}` and `ξ_p(l)` the product over the lists of the links of
the plaquette. Source: arXiv:1805.05347, lines 275–302 and 617–645; arXiv:1905.00652v2,
lines 404–434 and 383–400. -/
theorem globalConj_fermionicHamiltonian_mul_etaRep_matterRemoval
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (O : LinkOrder Λ) (hcz : c z = -1) (hz : z * z = 1)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → ℤ → ℂ) (m : V → ℂ) (t t' : E → ℂ)
    (b : StateSpace ℂ ℤ V E →ₗ[ℂ] (AdmissibleFlux Λ s →₀ ℂ)) :
    (eliminationSetup (integerPairing c) 1 (integerPairing_one c) Λ s O hz).globalConj
        (physEmb _ V E (fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
          plaq β f m t t')) *
        etaRep (integerPairing c) 1 (integerPairing_one c) Λ s O
          ((matterRemoval ℂ Λ s).symm.toLinearMap ∘ₗ embedEmpty ℂ Λ s ∘ₗ b) =
      etaRep (integerPairing c) 1 (integerPairing_one c) Λ s O
        ((matterRemoval ℂ Λ s).symm.toLinearMap ∘ₗ embedEmpty ℂ Λ s ∘ₗ
          ((diagEnd (fun l ↦ ∑ e, f e (l.1 e)) +
            (diagEnd (fun l ↦ ∑ v, m v * if gaussCharge Λ s l.1 v = 1 then 1 else 0) +
              (∑ p, (β p * O.pathCoeff (plaq p).2) •
                  (diagEnd (fun l : AdmissibleFlux Λ s ↦
                      (((plaq p).2.linkList.flatMap O.xiLinks).map fun ℓ ↦ (-1 : ℂ) ^ l.1 ℓ).prod) *
                    shiftEnd ℂ (plaqFlux (plaq p).2)) +
                (∑ e, (t e * -Complex.I) •
                    (diagEnd (fun l : AdmissibleFlux Λ s ↦
                        ((O.xiLinks e).map fun ℓ ↦ (-1 : ℂ) ^ l.1 ℓ).prod) *
                      (shiftEnd ℂ (raiseFlux hloop e) * diagEnd (raiseAmp ℂ e))) +
                  ∑ e, (t' e * Complex.I) •
                    (diagEnd (fun l : AdmissibleFlux Λ s ↦
                        ((O.xiLinks e).map fun ℓ ↦ (-1 : ℂ) ^ l.1 ℓ).prod) *
                      (shiftEnd ℂ (lowerFlux hloop e) * diagEnd (lowerAmp ℂ e))))))) ∘ₗ b)) := by
  rw [globalConj_fermionicHamiltonian_mul_etaRep _ _ _ Λ s z O hcz hz]
  congr 1
  simp only [signOp_eq_fluxDiag c Λ s hcz]
  rw [← LinearMap.comp_assoc, matterRemoval_symm_comp_embedEmpty, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, matterRemoval_symm_comp_embedEmpty, Module.End.mul_eq_comp,
    ← LinearMap.comp_assoc]
  congr 1
  exact signedHamiltonian_comp_embedFlux c Λ s hloop plaq (fun p ↦ β p * O.pathCoeff (plaq p).2)
    (fun p l ↦ (((plaq p).2.linkList.flatMap O.xiLinks).map fun ℓ ↦ (-1 : ℂ) ^ l ℓ).prod)
    (fun e l ↦ ((O.xiLinks e).map fun ℓ ↦ (-1 : ℂ) ^ l ℓ).prod) f m (fun e ↦ t e * -Complex.I)
    (fun e ↦ t' e * Complex.I)

end Integer

end FluxMatter

end LGT

end
