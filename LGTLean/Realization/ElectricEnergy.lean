/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProjectionDiagonal
import LGTLean.Realization.CompactElectric
import LGTLean.Realization.CompactIsotypic

/-!
# The unbounded electric energy for a compact gauge group

Let `G` be a second countable compact group with irreducible representations `D^J` of dimension
`d_J` and character `χ_J`, and `H` any Hilbert space. On `L²(G^E; H)` the projection `Π_J(e)` onto
the irreducible representation `J` of the link `e` is the electric operator of the function
`d_J conj χ_J` (`LGT.CompactGroup.coe_linkRepProj`),

`(Π_J(e) Ψ)(𝒢) = d_J ∫ conj χ_J(h) Ψ(𝒢[e ↦ h⁻¹ 𝒢(e)]) dμ(h)`.

For each link these projections are a resolution of the identity, and those of different links
commute. For any real functions `f_e` of the representation the electric energy

`H_E = Σ_e Σ_J f_e(J) Π_J(e)`

is therefore defined as the operator with the domain of all `Ψ` for which the sum exists
(`LGT.CompactGroup.electricEnergy`): its value is `(Σ_e f_e(J_e)) Ψ` on the states in which every
link `e` is in the representation `J_e`. It is self-adjoint
(`LGT.CompactGroup.isSelfAdjoint_electricEnergy`), without any condition on the growth or the sign
of `f_e`, and gauge invariant (`LGT.CompactGroup.gauge_mem_graph_electricEnergy`). For
`U(1)` and `f(j) = j²`, and for `SU(2)` and `f(j) = j (j + 1)`, it is the electric energy of the
Kogut–Susskind Hamiltonian.

A state that contains finitely many representations on each link is in the domain, and `H_E` acts on
it as the finite sum (`LGT.CompactGroup.sum_mem_graph_electricEnergy`). Its expectation value of
`H_E` is an average over the probability density of the gauge field
(`LGT.CompactGroup.inner_electricEnergy`).

**Convention.** `Π_J(e)` is the projection for the translations `Θᴸ_h` of the source end. The
functions of `𝒢(e)` in its range are the combinations of `conj D^J_{mn}`, that is, of the matrix
coefficients of the representation dual to `J`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–587, where
`Σ_j f_j Π_j` is an operator of one link, for `U(1)` and `SU(2)` in particular the electric energy,
and `H_E = Σ_{x,k} f_j Π_j(x,k)` is the sum over the links. Self-adjointness is not discussed
there.

## Main definitions

* `LGT.CompactGroup.linkRep` — the translations at the source end of a link.
* `LGT.CompactGroup.linkRepProj` — the projection `Π_J(e)`.
* `LGT.CompactGroup.electricEnergy` — the operator `Σ_e Σ_J f_e(J) Π_J(e)`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {V E : Type*} [Fintype E] [DecidableEq E]
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The translations `Θᴸ_h` at the source end of the link `e`**, `(Θᴸ_h Ψ)(𝒢) = Ψ(𝒢[e ↦ h⁻¹
𝒢(e)])`. -/
def linkRep (e : E) : G →* (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
    Lp H 2 (Measure.pi fun _ : E ↦ μ)) :=
  (linkShiftOp μ H e).comp (MonoidHom.inl G G)

theorem isUnitaryRep_linkRep (e : E) : IsUnitaryRep (linkRep μ H e) where
  continuous_apply Ψ := (continuous_linkShiftOp_apply μ e Ψ).comp
    (by fun_prop : Continuous fun h : G ↦ (h, (1 : G)))
  norm_apply_le h Ψ := (norm_linkShiftOp_apply μ e (h, 1) Ψ).le

variable [CompleteSpace H] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] (R : IrrepFamily G d)

/-- **The projection `Π_J(e)`** onto the irreducible representation `J` of the link `e`. Source:
arXiv:1710.11013, appendix `appe`, lines 552–564. -/
def linkRepProj (e : E) (J : ι) : linkAlgebra μ H e :=
  electricOp μ H e (isotypicCoeff R J)
    ((isotypicCoeff R J).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- **`Π_J(e)` is the electric operator of the function `d_J conj χ_J`**, by definition, and it is
the isotypic projection of the translations at the source end of the link. -/
theorem coe_linkRepProj (e : E) (J : ι) :
    (linkRepProj μ H R e J).val = isotypicProj μ (isUnitaryRep_linkRep μ H e) R J :=
  rfl

/-- **The projections `Π_J(e)` of one link are a resolution of the identity**: they are mutually
orthogonal, and `Σ_J Π_J(e) Ψ = Ψ`. -/
theorem isProjectionFamily_linkRepProj (e : E) :
    IsProjectionFamily fun J ↦ (linkRepProj μ H R e J).val :=
  isProjectionFamily_isotypicProj μ (isUnitaryRep_linkRep μ H e) R

theorem commute_linkRepProj {e e' : E} (h : e ≠ e') (J J' : ι) :
    Commute (linkRepProj μ H R e J).val (linkRepProj μ H R e' J').val :=
  commute_linkAlgebra μ H h (linkRepProj μ H R e J).property (linkRepProj μ H R e' J').property

/-- **The projections are gauge invariant operators of the link**: they commute with the
translations at both ends. -/
theorem linkRepProj_mem_invariants {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} (hD : Continuous D) (e : E) (J : ι) :
    linkRepProj μ H R e J ∈ (matterLink μ H hD e).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ Subtype.ext ?_, fun g ↦ Subtype.ext ?_⟩
  · exact (commute_isotypicProj μ (isUnitaryRep_linkRep μ H e) R J g).eq
  · refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    have h1 : ∀ h Φ, linkShiftOp μ H e (1, g) (linkRep μ H e h Φ) =
        linkRep μ H e h (linkShiftOp μ H e (1, g) Φ) := fun h ↦ by
      have h2 : Commute ((1, g) : G × G) (h, 1) :=
        Prod.commute_iff.mpr ⟨Commute.one_left _, Commute.one_right _⟩
      exact DFunLike.congr_fun (h2.map (linkShiftOp μ H e)).eq
    exact (averageOp_apply_of_intertwine μ (isUnitaryRep_linkRep μ H e)
      (isUnitaryRep_linkRep μ H e) _ h1 (isotypicCoeff R J) Ψ).symm

/-! ### The electric energy -/

/-- **The projections onto the states with the representation `j e` on every link `e`** are a
resolution of the identity. -/
theorem isProjectionFamily_jointProj :
    IsProjectionFamily (IsProjectionFamily.jointProj (fun e J ↦ (linkRepProj μ H R e J).val)
      fun _ _ h _ _ ↦ commute_linkRepProj (E := E) μ H R h _ _) :=
  .pi (isProjectionFamily_linkRepProj μ H R) _

/-- **The electric energy `H_E = Σ_e Σ_J f_e(J) Π_J(e)`** for arbitrary real functions `f_e` of the
representation of the link `e`, with its maximal domain. Source: arXiv:1710.11013, appendix `appe`,
lines 552–564, with the same function on all links. -/
def electricEnergy (f : E → ι → ℝ) :
    Lp H 2 (Measure.pi fun _ : E ↦ μ) →ₗ.[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ) :=
  (isProjectionFamily_jointProj μ H R).diagonal fun j ↦ ∑ e, f e (j e)

variable (f : E → ι → ℝ)

/-- **The electric energy is self-adjoint.** -/
theorem isSelfAdjoint_electricEnergy : IsSelfAdjoint (electricEnergy μ H R f) :=
  (isProjectionFamily_jointProj μ H R).isSelfAdjoint_diagonal _

variable {f}

/-- **The electric energy is the sum over the links**: if the sum `Σ_J f_e(J) Π_J(e) Ψ` exists for
every link `e`, then `Ψ` is in the domain and `H_E Ψ` is the sum over the links. -/
theorem sum_mem_graph_electricEnergy_of_forall {Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    {Φ : E → Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (h : ∀ e, (Ψ, Φ e) ∈ ((isProjectionFamily_linkRepProj μ H R e).diagonal (f e)).graph) :
    (Ψ, ∑ e, Φ e) ∈ (electricEnergy μ H R f).graph :=
  IsProjectionFamily.sum_mem_graph_diagonal_pi (isProjectionFamily_linkRepProj μ H R) _ h

/-- **On a state with finitely many representations on each link the electric energy is the finite
sum** `Σ_e Σ_{J ∈ s e} f_e(J) Π_J(e) Ψ`, a value of a bounded electric operator with a trigonometric
polynomial as coefficient function. -/
theorem sum_mem_graph_electricEnergy {Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)} {s : E → Finset ι}
    (hs : ∀ e, ∀ J ∉ s e, (linkRepProj μ H R e J).val Ψ = 0) :
    (Ψ, ∑ e, ∑ J ∈ s e, (f e J : ℂ) • (linkRepProj μ H R e J).val Ψ) ∈
      (electricEnergy μ H R f).graph :=
  sum_mem_graph_electricEnergy_of_forall μ H R fun e ↦
    (isProjectionFamily_linkRepProj μ H R e).sum_mem_graph_diagonal (hs e)

/-- **The coefficient function `Σ_{J ∈ s} f(J) d_J conj χ_J`** of a finite sum `Σ_{J ∈ s} f(J) Π_J`,
a trigonometric polynomial. -/
def energyCoeff (f : ι → ℝ) (s : Finset ι) : C(G, ℂ) :=
  ∑ J ∈ s, (f J : ℂ) • isotypicCoeff R J

/-- **The expectation value of the electric energy.** Let the state `Ψ = ∫ D𝒢 |𝒢⟩ ψ(𝒢)` contain on
each link `e` only the representations in a finite set `s e`. Then `Ψ` is in the domain of `H_E`,
and `⟨Ψ, H_E Ψ⟩ / ⟨Ψ, Ψ⟩` is the average over `p` of
`Σ_e ∫ c_e(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ dμ(h) / ⟨ψ(𝒢)|ψ(𝒢)⟩`,
`c_e = Σ_{J ∈ s e} f_e(J) d_J conj χ_J`. Source: arXiv:1710.11013, appendix `appe`, lines 552–587,
where the kernel is that of the infinite sum and no condition on the state is stated. -/
theorem inner_electricEnergy {ψ : (E → G) → H} (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ))
    {s : E → Finset ι} (hs : ∀ e, ∀ J ∉ s e, (linkRepProj μ H R e J).val (hψ.toLp ψ) = 0)
    {Φ : Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (hΦ : (hψ.toLp ψ, Φ) ∈ (electricEnergy μ H R f).graph) :
    ⟪hψ.toLp ψ, Φ⟫_ℂ / ⟪hψ.toLp ψ, hψ.toLp ψ⟫_ℂ =
      ∑ e, ∫ g, (∫ h, energyCoeff R (f e) (s e) h * ⟪ψ (Function.update g e (h * g e)), ψ g⟫_ℂ ∂μ) /
        ⟪ψ g, ψ g⟫_ℂ * (density (Measure.pi fun _ : E ↦ μ) ψ g : ℂ)
          ∂Measure.pi fun _ : E ↦ μ := by
  have hi : ∀ c : C(G, ℂ), Integrable c μ := fun c ↦
    c.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : Φ = ∑ e, (electricOp μ H e (energyCoeff R (f e) (s e)) (hi _)).val (hψ.toLp ψ) := by
    refine ((electricEnergy μ H R f).mem_graph_snd_inj hΦ
      (sum_mem_graph_electricEnergy μ H R hs) rfl).trans (Finset.sum_congr rfl fun e _ ↦ ?_)
    change _ = averageOp μ (isUnitaryRep_linkRep μ H e) (energyCoeff R (f e) (s e)) _
    rw [energyCoeff, averageOp_sum, sum_apply]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [averageOp_smul]; rfl
  rw [h1, inner_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ FibreL2.expect_eq_integral_div hψ
    (A := (electricOp μ H e (energyCoeff R (f e) (s e)) (hi _)).val.toLinearMap)
      (inner_electricOp μ e (hi _) hψ) fun g h ↦ by simp [h]

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)
  {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[ℂ] (H →L[ℂ] H))
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- **The electric energy is gauge invariant**: the gauge transformations preserve its domain and
commute with it. -/
theorem gauge_mem_graph_electricEnergy [Fintype V] (k : V → G)
    {Ψ Φ : Lp H 2 (Measure.pi fun _ : E ↦ μ)} (h : (Ψ, Φ) ∈ (electricEnergy μ H R f).graph) :
    (((matterSystem μ hD Λ emb hemb matter).gauge k : Module.End ℂ _) Ψ,
      ((matterSystem μ hD Λ emb hemb matter).gauge k : Module.End ℂ _) Φ) ∈
        (electricEnergy μ H R f).graph := by
  refine IsProjectionFamily.map_mem_graph_diagonal _ (fun j Θ ↦ ?_) h
  have h1 : Commute ((matterSystem μ hD Λ emb hemb matter).gauge k : Module.End ℂ _)
      (coeEnd _ (IsProjectionFamily.jointProj (fun e J ↦ (linkRepProj μ H R e J).val)
        (fun _ _ h _ _ ↦ commute_linkRepProj μ H R h _ _) j)) := by
    rw [IsProjectionFamily.jointProj, Finset.map_noncommProd]
    exact Finset.noncommProd_commute _ _ _ _ fun e _ ↦ commute_of_conjAlgEquiv_apply_eq
      ((matterSystem μ hD Λ emb hemb matter).conj_gauge_linkEmb_of_mem_invariants k e
        (linkRepProj_mem_invariants μ H R hD e (j e)))
  exact (DFunLike.congr_fun h1.eq Θ).symm

end CompactGroup

end LGT

end
