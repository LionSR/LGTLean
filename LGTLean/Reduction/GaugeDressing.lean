/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxValue
import LGTLean.Reduction.ProductVacuum.Symmetry
import LGTLean.Rep.ConfigEmbedding

/-!
# Gauge-invariant eigenvectors and the dressing of the strong-coupling vacuum

Choose finitely many states of every link of a tensor-product gauge system, taken from a basis, such
that the left and right translations of the link preserve their span. A Hamiltonian compressed to
the configurations of these states is a matrix `1 ⊗ H` on `M ⊗ ℂ^Ω`, with `M` the space of the
matter. Let the vacuum of `H` have a dressing by an invertible matrix `S` that commutes with the
gauge transformations of the links (`LGT.ProductVacuum.IsSymmetricDressing`). This file derives the
energies of the gauge-invariant eigenvectors from the Gauss law:

* a gauge-invariant eigenvector `Φ` has a nonzero component `φ` along the matter such that the
  coefficients of `S⁻¹ φ` are coefficients of a gauge-invariant state
  (`LGT.ProductVacuum.IsSymmetricDressing.exists_undressed`);
* so if the Gauss law requires at least `n` excited links in the configurations of a gauge-invariant
  state, the energy is at least `E₀ + δ n`
  (`LGT.ProductVacuum.IsSymmetricDressing.eq_or_add_mul_le`,
  `LGT.ProductVacuum.IsSymmetricDressing.add_mul_le`).

The gauge group, its representation, the lattice and the states of the links are arbitrary. The
file is used for `SU(2)` in the representation basis
(`LGTLean/Models/SU2Lattice/VacuumDressing.lean`) and for `SU(N)` on the representative functions
(`LGTLean/Models/YangMills/CutoffHamiltonian.lean`).

Source: the strong-coupling picture of arXiv:1503.02312v2, lines 1075–1157; the statements with a
perturbation are ours.
-/

open ManyBody
open scoped TensorProduct Matrix ComplexOrder

noncomputable section

/-- **The second min–max value from a simple ground state**: if two independent eigenvectors have
eigenvalues at most `e`, every eigenvalue is `E₁` or at least `E₁ + Δ`, and the eigenvalue `E₁` is
simple, then `E₁ + Δ ≤ e`. -/
theorem ManyBody.add_le_of_linearIndependent_pair {M : Type*} [AddCommGroup M] [Module ℂ M]
    {T : Module.End ℂ M} {Φ : Fin 2 → M} (hΦ : LinearIndependent ℂ Φ) {E₁ Δ e : ℝ}
    (h : ∀ i, ∃ t : ℝ, T (Φ i) = (t : ℂ) • Φ i ∧ t ≤ e ∧ (t = E₁ ∨ E₁ + Δ ≤ t)) {Ω : M}
    (hΩ : ∀ Ψ, T Ψ = (E₁ : ℂ) • Ψ → ∃ c : ℂ, Ψ = c • Ω) : E₁ + Δ ≤ e := by
  have key : ∀ i, E₁ + Δ ≤ e ∨ ∃ c : ℂ, Φ i = c • Ω := fun i ↦ by
    obtain ⟨t, ht, hte, rfl | h'⟩ := h i
    · exact Or.inr (hΩ _ ht)
    · exact Or.inl (h'.trans hte)
  rcases key 0 with h1 | ⟨a, ha⟩
  · exact h1
  rcases key 1 with h2 | ⟨b, hb⟩
  · exact h2
  have h3 := (LinearIndependent.pair_iff.mp (?_ : LinearIndependent ℂ ![Φ 0, Φ 1])) b (-a) (by
    rw [ha, hb, smul_smul, smul_smul, ← add_smul]
    ring_nf
    exact zero_smul _ _)
  · exact absurd (by rw [hb, h3.1, zero_smul]) (hΦ.ne_zero 1)
  · convert hΦ using 1
    funext i
    fin_cases i <;> rfl

namespace LGT

/-! ### Matrices on the second factor -/

section Factor

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {Ω : Type*} [Fintype Ω]

/-- An eigenvalue of a Hermitian matrix is real. -/
theorem ofReal_re_of_mulVec_eq {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian)
    {φ : Ω → ℂ} (hφ : φ ≠ 0) {lam : ℂ} (h : A *ᵥ φ = lam • φ) : ((lam.re : ℝ) : ℂ) = lam := by
  have h1 : star φ ⬝ᵥ (A *ᵥ φ) = lam * (star φ ⬝ᵥ φ) := by
    rw [h, dotProduct_smul, smul_eq_mul]
  have h2 : star φ ⬝ᵥ (A *ᵥ φ) = star lam * (star φ ⬝ᵥ φ) := by
    rw [Matrix.dotProduct_mulVec, ← hA.eq, ← Matrix.star_mulVec, h, star_smul, smul_dotProduct,
      smul_eq_mul]
  have h3 : star φ ⬝ᵥ φ ≠ 0 := fun h0 ↦ hφ (dotProduct_star_self_eq_zero.mp h0)
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h3 (h2.symm.trans h1))

/-- The components along the matter of an eigenvector of `1 ⊗ H` are eigenvectors of `H`. -/
theorem mulVec_matterComponent {H : Matrix Ω Ω ℂ} {lam : ℂ} {Φ : M ⊗[ℂ] (Ω → ℂ)}
    (h : H.mulVecLin.lTensor M Φ = lam • Φ) (f : M →ₗ[ℂ] ℂ) :
    H *ᵥ matterComponent f Φ = lam • matterComponent f Φ := by
  have h' := congrArg (matterComponent f) h
  rwa [matterComponent_lTensor, map_smul] at h'

/-- For a Hermitian matrix `H`, the operator `1 ⊗ H` is symmetric in every orthonormal product
basis. -/
theorem isAdjoint_lTensor_mulVecLin {κ : Type*} (b : Module.Basis κ ℂ M) {H : Matrix Ω Ω ℂ}
    (hH : H.IsHermitian) : IsAdjoint (b.tensorProduct (Pi.basisFun ℂ Ω))
      (H.mulVecLin.lTensor M) (H.mulVecLin.lTensor M) := by
  classical
  rw [isAdjoint_iff]
  rintro ⟨m, y⟩ ⟨m', y'⟩
  rw [Module.Basis.tensorProduct_apply', Module.Basis.tensorProduct_apply',
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, smul_eq_mul]
  have h := congrFun (congrFun hH.eq y) y'
  rw [Matrix.conjTranspose_apply] at h
  by_cases hm : m = m'
  · simp [hm, ← h]
  · simp [hm, Ne.symm hm]

end Factor

/-! ### Dressings -/

namespace ProductVacuum

namespace IsSymmetricDressing

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {H : Matrix (Config X) (Config X) ℂ} {δ E₀ : ℝ}

section Energies

variable {𝒲 : Set (Matrix (Config X) (Config X) ℂ)} {S : (Matrix (Config X) (Config X) ℂ)ˣ}
  (hS : IsSymmetricDressing o H δ 𝒲 S (E₀ : ℂ))

include hS

theorem dressed_ne_zero : S.val *ᵥ Pi.single o 1 ≠ 0 := fun h' ↦ by
  have := hS.apply_vacuum
  rw [h'] at this
  exact zero_ne_one this

/-- Every energy is `E₀` or at least `E₀ + δ`, for any matter. -/
theorem eq_or_add_le {M : Type*} [AddCommGroup M] [Module ℂ M] {Φ : M ⊗[ℂ] (Config X → ℂ)}
    (hΦ : Φ ≠ 0) {t : ℝ} (h : H.mulVecLin.lTensor M Φ = (t : ℂ) • Φ) : t = E₀ ∨ E₀ + δ ≤ t := by
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Module.Free.chooseBasis ℂ M) hΦ
  refine or_iff_not_imp_left.mpr fun hE ↦ ?_
  have := hS.gap 1 t _ hm (mulVec_matterComponent h _) (fun h' ↦ hE (Complex.ofReal_injective h'))
    fun x _ hx ↦ one_le_card_excited _ hx
  rwa [Complex.ofReal_re, Complex.ofReal_re, Nat.cast_one, mul_one] at this

/-- **The ground state is unique** if the space of the matter is one-dimensional. -/
theorem exists_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ M] {κ : Type*} [Unique κ]
    (b : Module.Basis κ ℂ M) {Φ : M ⊗[ℂ] (Config X → ℂ)}
    (h : H.mulVecLin.lTensor M Φ = (E₀ : ℂ) • Φ) :
    ∃ c : ℂ, Φ = c • (b default ⊗ₜ[ℂ] (S.val *ᵥ Pi.single o 1)) := by
  refine ⟨matterComponent (b.coord default) Φ o, ?_⟩
  rw [← TensorProduct.tmul_smul, ← hS.eq_smul _ (mulVec_matterComponent h (b.coord default)),
    ← sub_eq_zero]
  by_contra hne
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero b hne
  refine hm ?_
  obtain rfl : m = default := Subsingleton.elim _ _
  have h2 : b.coord default (b default) = 1 := by simp
  rw [map_sub, matterComponent_tmul, h2, one_smul, sub_self]

end Energies

/-! ### Gauge-invariant eigenvectors -/

section Gauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V : Type*} [DecidableEq V] [Fintype V] {Λ : Lattice V E}
  {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κL : E → Type*} {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)} {t : ∀ e, X e → κL e}
  (ht : ∀ e, Function.Injective (t e)) {w : (V → G) → ∀ e, Matrix (X e) (X e) ℂ}
  (hw : ∀ g e a, ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End ℂ (ML e))
    (bL e (t e a)) = ∑ b, w g e b a • bL e (t e b))
  {S : (Matrix (Config X) (Config X) ℂ)ˣ}
  (hS : IsSymmetricDressing o H δ (Matrix.piKronecker '' Set.range w) S (E₀ : ℂ))

include hw hS

/-- **The dressed vacuum is gauge invariant**, with a gauge-invariant state `m₀` of the matter. -/
theorem dressed_mem_physical (ho : ∀ g, FixesVacuum o (w g)) {m₀ : ⨂[ℂ] v, MM v}
    (hm₀ : ∀ g : V → G, (PiTensorProduct.map fun v ↦
      ((matter v).charge (g v) : Module.End ℂ (MM v))) m₀ = m₀) :
    (configEmb fun e a ↦ bL e (t e a)).lTensor _ (m₀ ⊗ₜ[ℂ] (S.val *ᵥ Pi.single o 1)) ∈
      (GaugeSystem.tensor Λ link matter).physical := by
  refine (GaugeSystem.mem_physical_iff _ _).mpr fun g ↦ ?_
  rw [GaugeSystem.gauge_lTensor_configEmb link matter hw g, TensorProduct.map_tmul, hm₀,
    Matrix.mulVecLin_apply, hS.mulVec_dressed ⟨_, ⟨g, rfl⟩, rfl⟩ (ho g).piKronecker_mulVec_vacuum]

include ht

/-- **Undressing a gauge-invariant eigenvector**: a gauge-invariant eigenvector `Φ` of `1 ⊗ H` has a
nonzero component `φ` along the matter that is an eigenvector of `H`, and the coefficients of
`S⁻¹ φ` are coefficients of a gauge-invariant state. So the Gauss law applies to `S⁻¹ φ`. -/
theorem exists_undressed {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config X → ℂ)}
    (hphys : (configEmb fun e a ↦ bL e (t e a)).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (GaugeSystem.tensor Λ link matter).physical) (hΦ : Φ ≠ 0) {lam : ℂ}
    (h : H.mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ = lam • Φ) :
    ∃ φ : Config X → ℂ, φ ≠ 0 ∧ H *ᵥ φ = lam • φ ∧
      ∃ Ψ' ∈ (GaugeSystem.tensor Λ link matter).physical, ∃ m : ∀ v, κM v, ∀ y,
        (S⁻¹.val *ᵥ φ) y = (productBasis bM bL).repr Ψ' (m, fun e ↦ t e (y e)) := by
  obtain ⟨m, hm⟩ := exists_matterComponent_ne_zero (Basis.piTensorProduct bM) hΦ
  refine ⟨_, hm, mulVec_matterComponent h ((Basis.piTensorProduct bM).coord m), _,
    GaugeSystem.mem_physical_of_commute link matter hw (configEmb_injective bL ht) (A := S⁻¹.val)
      (fun g ↦ hS.commute_inv ⟨_, ⟨g, rfl⟩, rfl⟩) hphys, m, fun y ↦ ?_⟩
  rw [productBasis, repr_lTensor_configEmb bL ht, matterComponent_lTensor]
  rfl

/-- **The energies of a sector that contains the vacuum**: if every configuration other than the
vacuum in a gauge-invariant state has at least `k` excited links, the energy of a gauge-invariant
eigenvector is `E₀` or at least `E₀ + δ k`. -/
theorem eq_or_add_mul_le {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {k : ℕ}
    (hk : ∀ Ψ ∈ (GaugeSystem.tensor Λ link matter).physical, ∀ m (y : Config X),
      (productBasis bM bL).repr Ψ (m, fun e ↦ t e (y e)) ≠ 0 → y ≠ o → k ≤ (excited o y).card)
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config X → ℂ)}
    (hphys : (configEmb fun e a ↦ bL e (t e a)).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (GaugeSystem.tensor Λ link matter).physical) (hΦ : Φ ≠ 0) {r : ℝ}
    (h : H.mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ = (r : ℂ) • Φ) : r = E₀ ∨ E₀ + δ * k ≤ r := by
  refine or_iff_not_imp_left.mpr fun hrE ↦ ?_
  obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ :=
    hS.exists_undressed link matter ht hw bM hphys hΦ h
  have key := hS.gap k r φ hφ hφH (fun h' ↦ hrE (Complex.ofReal_injective h'))
    fun y hy hyo ↦ hk Ψ' hΨ' m y (hrepr y ▸ hy) hyo
  rwa [Complex.ofReal_re, Complex.ofReal_re] at key

/-- **The energies of a sector without the vacuum**: if every configuration in a gauge-invariant
state has at least `k` excited links, the energy of a gauge-invariant eigenvector is at least
`E₀ + δ k`. -/
theorem add_mul_le (hδ : 0 ≤ δ) {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {k : ℕ}
    (hk : ∀ Ψ ∈ (GaugeSystem.tensor Λ link matter).physical, ∀ m (y : Config X),
      (productBasis bM bL).repr Ψ (m, fun e ↦ t e (y e)) ≠ 0 → k ≤ (excited o y).card)
    {Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (Config X → ℂ)}
    (hphys : (configEmb fun e a ↦ bL e (t e a)).lTensor (⨂[ℂ] v, MM v) Φ ∈
      (GaugeSystem.tensor Λ link matter).physical) (hΦ : Φ ≠ 0) {r : ℝ}
    (h : H.mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ = (r : ℂ) • Φ) : E₀ + δ * k ≤ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.cast_zero, mul_zero, add_zero]
    rcases hS.eq_or_add_le hΦ h with rfl | ht
    · exact le_rfl
    · linarith
  · obtain ⟨φ, hφ, hφH, Ψ', hΨ', m, hrepr⟩ :=
      hS.exists_undressed link matter ht hw bM hphys hΦ h
    have key := hS.le_of_forall_le hk0 hφ hφH fun y hy ↦ hk Ψ' hΨ' m y (hrepr y ▸ hy)
    rwa [Complex.ofReal_re, Complex.ofReal_re] at key

end Gauge

end IsSymmetricDressing

end ProductVacuum

end LGT

end
