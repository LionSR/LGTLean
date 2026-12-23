/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.GlobalSymmetry
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.NaiveFermion

/-!
# Abelian gauge theory with several species of fermions on a lattice

On an arbitrary lattice, every link carries a flux in an additive group `F`, as in
`LGT.FluxMatter`, and every vertex carries matter with several species, indexed by `n`, of the
same charge: the gauge group acts on the multiplets `ψ_v = (ψ_{v,a})_a` through a character `c`
times the identity. The sites are arbitrary: any space with a basis `X v` and any operators
`ψ_{v,a}`, `ψ†_{v,a}` with this covariance, made fermionic by Jordan–Wigner strings of elements
`τ_v`. The Hamiltonian is
`H = Σ_e f_e(l_e) + Σ_v M_v + Σ_p β_p tr W(p) + Σ_e ψ†_{src e} t_e U_e ψ_{dst e}
  + Σ_e ψ†_{dst e} t'_e U_e† ψ_{src e}`
with matrices `t_e`, `t'_e` on the species index and any gauge-invariant operators `M_v` of the
sites, such as `Σ_a m_{v,a} ψ†_{v,a} ψ_{v,a}` with masses and chemical potentials depending on
the species.

This file proves that the Hamiltonian is gauge invariant and that an operator `Σ_v T_v` that
acts on the species index of every multiplet by one matrix `Y` commutes with it when `Y` commutes
with all `t_e`, `t'_e` and `T_v` with `M_v`. With equal couplings of all species this is the
flavour symmetry; with diagonal couplings it is the conservation of the number of fermions of
every species.

Sources: Bañuls, Cichy, Cirac, Jansen and Kühn, arXiv:1611.00705, equation `hamiltonian` (the
Schwinger model with `F` flavours); Zohar, Cirac and Reznik, arXiv:1503.02312v2,
lines 1937–1966 (two species with matrix-valued hopping in `2 + 1` dimensions).

## Main definitions

* `LGT.SpeciesMatter.system`, `LGT.SpeciesMatter.hamiltonian`.

## Main results

* `LGT.SpeciesMatter.commute_gauge_hamiltonian` — **gauge invariance**.
* `LGT.SpeciesMatter.commute_globalGenerator_hamiltonian` — **the symmetries on the species
  index**.
* `LGT.SpeciesMatter.diracHopping_forward`, `LGT.SpeciesMatter.diracHopping_backward` — the
  hopping terms as sums over pairs of species.
-/

open scoped TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SpeciesMatter

open AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n]
  [DecidableEq n] {X : V → Type*}
  (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜)))

/-- The state space: a basis `X v` for every vertex and a flux in `F` for every link. -/
abbrev StateSpace (𝕜 : Type*) [CommRing 𝕜] (F : Type*) {V : Type*} (X : V → Type*) (E : Type*) :
    Type _ :=
  (⨂[𝕜] v : V, (X v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (F →₀ 𝕜))

/-- The gauge system: links with flux in `F`, whose link variable is the identity on the species
index, and the sites `site`. -/
def system : GaugeSystem Λ (scalarRep c n) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun v ↦ Module.End 𝕜 (X v →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 F X E)) :=
  GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun v ↦ X v →₀ 𝕜) Λ
    (fun _ ↦ diagonalLink n (gaugeLink χ u hc)) site

/-- The Wilson line of a path is a multiple of the identity on the species index. -/
theorem exists_wilsonLine_eq_diagonal : ∀ {x y : V} (p : Λ.Path x y),
    ∃ w, (system χ u hc Λ site).wilsonLine p = diagonal fun _ ↦ w
  | _, _, .nil _ => ⟨1, by simp⟩
  | _, _, .forward e p => by
    obtain ⟨w, hw⟩ := exists_wilsonLine_eq_diagonal p
    refine ⟨(system χ u hc Λ site).linkEmb e (raise u) * w, ?_⟩
    have hU : (system χ u hc Λ site).U e =
        diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (raise u) := by
      rw [GaugeSystem.U]
      exact diagonal_map (map_zero _)
    rw [GaugeSystem.wilsonLine_forward, hw, hU, diagonal_mul_diagonal]
  | _, _, .backward e p => by
    obtain ⟨w, hw⟩ := exists_wilsonLine_eq_diagonal p
    refine ⟨(system χ u hc Λ site).linkEmb e (lower u) * w, ?_⟩
    have hU : (system χ u hc Λ site).Urev e =
        diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (lower u) := by
      rw [GaugeSystem.Urev]
      exact diagonal_map (map_zero _)
    rw [GaugeSystem.wilsonLine_backward, hw, hU, diagonal_mul_diagonal]

/-- Every matrix on the species index commutes with the Wilson lines. -/
theorem commute_liftMatrix_wilsonLine (Y : Matrix n n 𝕜) {x y : V} (p : Λ.Path x y) :
    Commute (liftMatrix (Module.End 𝕜 (StateSpace 𝕜 F X E)) Y)
      ((system χ u hc Λ site).wilsonLine p) := by
  obtain ⟨w, hw⟩ := exists_wilsonLine_eq_diagonal χ u hc Λ site p
  rw [hw, Commute, SemiconjBy]
  ext i j : 1
  rw [mul_diagonal, diagonal_mul, liftMatrix_apply, Algebra.commutes]

variable [LinearOrder V] [Fintype V] (τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))

/-- The hopping term along the link `e` as a sum over pairs of species. -/
theorem diracHopping_forward (t : Matrix n n 𝕜) (e : E) :
    (system χ u hc Λ site).diracHopping τ t
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) =
      ∑ b, ∑ a, t a b • ((system χ u hc Λ site).jwCreation τ (Λ.src e) a *
        ((system χ u hc Λ site).linkEmb e (raise u) *
          (system χ u hc Λ site).jwAnnihilation τ (Λ.dst e) b)) := by
  have hU : (system χ u hc Λ site).U e =
      diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (raise u) := by
    rw [GaugeSystem.U]
    exact diagonal_map (map_zero _)
  rw [GaugeSystem.diracHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one, hU]
  simp only [dotProduct, vecMul, mulVec_diagonal, liftMatrix_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Algebra.commutes, mul_assoc, Algebra.smul_def]

/-- The hopping term against the link `e` as a sum over pairs of species. -/
theorem diracHopping_backward (t : Matrix n n 𝕜) (e : E) :
    (system χ u hc Λ site).diracHopping τ t
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) =
      ∑ b, ∑ a, t a b • ((system χ u hc Λ site).jwCreation τ (Λ.dst e) a *
        ((system χ u hc Λ site).linkEmb e (lower u) *
          (system χ u hc Λ site).jwAnnihilation τ (Λ.src e) b)) := by
  have hU : (system χ u hc Λ site).Urev e =
      diagonal fun _ ↦ (system χ u hc Λ site).linkEmb e (lower u) := by
    rw [GaugeSystem.Urev]
    exact diagonal_map (map_zero _)
  rw [GaugeSystem.diracHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    Matrix.mul_one, hU]
  simp only [dotProduct, vecMul, mulVec_diagonal, liftMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Algebra.commutes, mul_assoc, Algebra.smul_def]

/-! ### The Hamiltonian -/

variable [Fintype E] {P : Type*} [Fintype P]

/-- **The Hamiltonian of abelian lattice gauge theory with several species**: electric energies
`f`, operators `M` of the sites, magnetic couplings `β` of the closed paths `plaq`, and hopping
matrices `t` along and `t'` against every link. For one flux direction and `F` flavours this is
arXiv:1611.00705, equation `hamiltonian`. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)) (t t' : E → Matrix n n 𝕜) :
    Module.End 𝕜 (StateSpace 𝕜 F X E) :=
  ∑ e, (system χ u hc Λ site).linkEmb e (fluxOperator (f e)) +
    (∑ v, (system χ u hc Λ site).matterEmb v (M v) +
      (∑ p, β p • (system χ u hc Λ site).wilsonLoop (plaq p).2 +
        (∑ e, (system χ u hc Λ site).diracHopping τ (t e)
            (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
          ∑ e, (system χ u hc Λ site).diracHopping τ (t' e)
            (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)))))

variable {site τ}

/-- **Gauge invariance** of abelian lattice gauge theory with several species, on every lattice,
for every ordering of the vertices and all hopping matrices, when the operators of the sites and
the string elements are gauge invariant. -/
theorem commute_gauge_hamiltonian (hτ : ∀ v, τ v ∈ (site v).invariants)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, M v ∈ (site v).invariants)
    (t t' : E → Matrix n n 𝕜) (g : V → G) :
    Commute ((system χ u hc Λ site).gauge g : Module.End 𝕜 (StateSpace 𝕜 F X E))
      (hamiltonian χ u hc Λ site τ plaq β f M t t') := by
  set S := system χ u hc Λ site
  have hf : ∀ e, fluxOperator (f e) ∈ (S.link e).invariants := fun e ↦
    fluxOperator_mem_invariants χ u hc (f e)
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  rw [hamiltonian]
  simp only [map_add, map_sum, map_smul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun e _ ↦
    S.conj_gauge_linkEmb_of_mem_invariants g e (hf e)) (congrArg₂ _ (Finset.sum_congr rfl fun v _ ↦
    S.conj_gauge_matterEmb_of_mem_invariants g v (hM v)) (congrArg₂ _ (Finset.sum_congr rfl
    fun p _ ↦ congrArg _ (S.conj_gauge_wilsonLoop g _)) (congrArg₂ _
    (Finset.sum_congr rfl fun e _ ↦ ?_) (Finset.sum_congr rfl fun e _ ↦ ?_))))
  · exact S.conj_gauge_diracHopping hτ (fun h ↦ commute_scalarRep c n (t e) h) g _
  · exact S.conj_gauge_diracHopping hτ (fun h ↦ commute_scalarRep c n (t' e) h) g _

/-- **The symmetries on the species index.** Let `T_v` act on the multiplets of the site `v` by
the matrix `Y`: `[T_v, ψ†_v] = ψ†_v Y`, `[T_v, ψ_v] = -Y ψ_v`. If `Y` commutes with the hopping
matrices, and `T_v` with the string element and with the operator `M_v` of its site, then
`Σ_v T_v` commutes with the Hamiltonian. -/
theorem commute_globalGenerator_hamiltonian {Y : Matrix n n 𝕜}
    {T : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hT : ∀ v, (site v).IsGenerator Y (T v))
    (hτ : ∀ v, Commute (T v) (τ v)) (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Commute (T v) (M v))
    {t t' : E → Matrix n n 𝕜} (ht : ∀ e, Commute Y (t e)) (ht' : ∀ e, Commute Y (t' e)) :
    Commute ((system χ u hc Λ site).globalGenerator T)
      (hamiltonian χ u hc Λ site τ plaq β f M t t') := by
  set S := system χ u hc Λ site
  exact (Commute.sum_right _ _ _ fun e _ ↦ S.commute_globalGenerator_linkEmb T e _).add_right
    ((Commute.sum_right _ _ _ fun v _ ↦ S.commute_globalGenerator_matterEmb (hM v)).add_right
      ((Commute.sum_right _ _ _ fun p _ ↦
        (S.commute_globalGenerator_wilsonLoop _).smul_right _).add_right
      ((Commute.sum_right _ _ _ fun e _ ↦ S.commute_globalGenerator_diracHopping hT hτ (ht e) _
        (commute_liftMatrix_wilsonLine χ u hc Λ site Y _)).add_right
      (Commute.sum_right _ _ _ fun e _ ↦ S.commute_globalGenerator_diracHopping hT hτ (ht' e) _
        (commute_liftMatrix_wilsonLine χ u hc Λ site Y _)))))

end SpeciesMatter

end LGT

end
