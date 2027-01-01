/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HilbertSpace
import LGTLean.Net.MinMaxEigenvalues
import LGTLean.Net.UnitaryEquivalence
import LGTLean.Rep.SystemCongr

/-!
# The Yang–Mills Hamiltonian in another picture of the link space

The Hamiltonian `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` is defined on the
representative functions of the group (`LGT.YangMills.couplingHamiltonian`), with the inner product
of `L²(G^E)`.
Other files define it on wave functions of the flux of `U(1)` or in the spin basis of `SU(2)`. This
file proves that all of these are the same operator, for every link `ℓ` on a space `N` with a link
equivalence `w : N ≃ Space D` (`LGT.GaugeLink.IsEquiv`) that carries the electric energy `K` of `N`
into the Casimir and an orthonormal basis of `N` into an orthonormal basis of `L²(G)`:

* `LGT.tensorCongr` carries the Hamiltonian `LGT.YangMills.pictureHamiltonian` of the link `ℓ` into
  the Yang–Mills Hamiltonian (`LGT.YangMills.tensorCongr_pictureHamiltonian`), for arbitrary matter;
* the min–max values agree on every space of states (`LGT.YangMills.minMaxValue_picture`), in
  particular on the physical states (`LGT.YangMills.minMaxValue_physical_picture`);
* there is a unitary map of the Hilbert spaces, `ℓ²` of the configurations of the labels and
  `L²(G^E; ℂ^m)`, that carries the closed operators into each other
  (`LGT.YangMills.exists_unitary_picture`).

The instances are in `LGTLean/Examples/FluxPictureU1.lean` and
`LGTLean/Models/SU2Lattice/SpinPicture.lean`. Source of the equivalence of the pictures of one link:
arXiv:1409.3085v2, lines 92–110 and 694–697; arXiv:1511.08426, lines 188–193.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

section Algebra

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {MM MM' : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (MM' v)]
  [∀ v, Module ℂ (MM' v)] {N : Type*} [AddCommGroup N] [Module ℂ N]
  (ℓ : GaugeLink D (Module.End ℂ N)) (K : Module.End ℂ N) (Λ : Lattice V E)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (matter' : ∀ v, Matter D (Module.End ℂ (MM' v)))
  (a : E → ℝ) {P : Type*} [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

/-- The electric energy `Σ_e a_e K_e` of the link `ℓ` with the electric energy `K`. -/
def pictureElectric : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :=
  (GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).electric fun e ↦ (a e : ℂ) • K

omit [Fintype E] in
/-- The magnetic energy `Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` of the link `ℓ`. -/
def pictureMagnetic : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :=
  ∑ p, (β p • (GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).wilsonLoop (plaq p).2 +
    star (β p) • (GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).wilsonLoop (plaq p).2.reverse)

/-- **The Hamiltonian** `Σ_e a_e K_e + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` **of a link** `ℓ` with the
electric energy `K` on an arbitrary link space. -/
def pictureHamiltonian : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :=
  pictureElectric ℓ K Λ matter a + pictureMagnetic ℓ Λ matter β plaq

variable {ℓ K Λ matter matter' a β plaq} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {w : N ≃ₗ[ℂ] Space D} {z : ∀ v, MM v ≃ₗ[ℂ] MM' v}

theorem tensorCongr_pictureElectric (hK : ∀ x, w (K x) = casimir T (w x))
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    tensorCongr z (fun _ ↦ w) (pictureElectric ℓ K Λ matter a ψ) =
      (system Λ matter').electric (fun e ↦ (a e : ℂ) • casimir T)
        (tensorCongr z (fun _ ↦ w) ψ) := by
  rw [pictureElectric, GaugeSystem.electric, GaugeSystem.electric, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ tensorCongr_linkEmb (link' := fun _ ↦ gaugeLink D)
    (matter' := matter') (w := fun _ ↦ w) e (fun x ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hK]) ψ

omit [Fintype E] in
theorem tensorCongr_pictureMagnetic (hw : ℓ.IsEquiv (gaugeLink D) w)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    tensorCongr z (fun _ ↦ w) (pictureMagnetic ℓ Λ matter β plaq ψ) =
      magnetic Λ matter' β plaq (tensorCongr z (fun _ ↦ w) ψ) := by
  have h : ∀ {x : V} (p : Λ.Path x x) ψ, tensorCongr z (fun _ ↦ w)
      ((GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).wilsonLoop p ψ) =
        (system Λ matter').wilsonLoop p (tensorCongr z (fun _ ↦ w) ψ) := fun p ψ ↦
    tensorCongr_wilsonLoop (link' := fun _ ↦ gaugeLink D) (matter' := matter') (fun _ ↦ hw) p ψ
  simp only [pictureMagnetic, magnetic, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_sum, map_add, map_smul, h]

/-- **The Hamiltonians of the two pictures correspond.** -/
theorem tensorCongr_pictureHamiltonian (hw : ℓ.IsEquiv (gaugeLink D) w)
    (hK : ∀ x, w (K x) = casimir T (w x)) (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    tensorCongr z (fun _ ↦ w) (pictureHamiltonian ℓ K Λ matter a β plaq ψ) =
      couplingHamiltonian Λ matter' T a β plaq (tensorCongr z (fun _ ↦ w) ψ) := by
  rw [pictureHamiltonian, LinearMap.add_apply, map_add,
    tensorCongr_pictureElectric (matter' := matter') hK,
    tensorCongr_pictureMagnetic (matter' := matter') hw]
  rfl

end Algebra

section Spectrum

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {MM MM' : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ v, AddCommGroup (MM' v)] [∀ v, Module ℂ (MM' v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {μ : Measure G} [IsFiniteMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {matter' : ∀ v, Matter D (Module.End ℂ (MM' v))}
  {N : Type*} [AddCommGroup N] [Module ℂ N] {ℓ : GaugeLink D (Module.End ℂ N)}
  {K : Module.End ℂ N} {a : E → ℝ} {P : Type*} [Fintype P] {β : P → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {w : N ≃ₗ[ℂ] Space D} {z : ∀ v, MM v ≃ₗ[ℂ] MM' v} {κ : Type*} {b : Module.Basis κ ℂ N}

omit [DecidableEq E] in
/-- **The equivalence of the pictures is an isometry** of the inner product of the labels with the
inner product of `L²(G^E; ℂ^m)`. -/
theorem latticeInner_tensorCongr
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner (b.map w) f f')
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) :
    latticeInner (fun v ↦ (bM v).map (z v)) μ (tensorCongr z (fun _ ↦ w) ψ)
        (tensorCongr z (fun _ ↦ w) φ) = basisInner (productBasis bM fun _ : E ↦ b) ψ φ := by
  rw [latticeInner_eq_basisInner _ μ hD hU hb, ← map_productBasis bM (fun _ : E ↦ b) z fun _ ↦ w,
    basisInner_map]

/-- **The min–max values of the two pictures agree** on every space of states. -/
theorem minMaxValue_picture (hw : ℓ.IsEquiv (gaugeLink D) w)
    (hK : ∀ x, w (K x) = casimir T (w x))
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner (b.map w) f f')
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N))) (k : ℕ) :
    minMaxValue (fun v ↦ (bM v).map (z v)) μ (couplingHamiltonian Λ matter' T a β plaq)
        (L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap) k =
      minMaxValueOn (productBasis bM fun _ : E ↦ b) (pictureHamiltonian ℓ K Λ matter a β plaq)
        L k := by
  rw [minMaxValue, rayleighBounds_eq _ μ hD hU hb,
    ← map_productBasis bM (fun _ : E ↦ b) z fun _ ↦ w,
    minMaxBoundsOn_map fun ψ ↦ (tensorCongr_pictureHamiltonian (matter := matter) hw hK ψ).symm,
    minMaxValueOn]

/-- **The min–max values on the physical states agree.** -/
theorem minMaxValue_physical_picture (hw : ℓ.IsEquiv (gaugeLink D) w)
    (hK : ∀ x, w (K x) = casimir T (w x))
    (hz : ∀ v g x, z v (((matter v).charge g : Module.End ℂ (MM v)) x) =
      ((matter' v).charge g : Module.End ℂ (MM' v)) (z v x))
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner (b.map w) f f') (k : ℕ) :
    minMaxValue (fun v ↦ (bM v).map (z v)) μ (couplingHamiltonian Λ matter' T a β plaq)
        (system Λ matter').physical k =
      minMaxValueOn (productBasis bM fun _ : E ↦ b) (pictureHamiltonian ℓ K Λ matter a β plaq)
        (GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).physical k := by
  rw [← minMaxValue_picture (z := z) (matter' := matter') hw hK hb]
  congr 1
  exact (map_tensorCongr_physical (fun _ ↦ hw) hz).symm

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι]

/-- **The two pictures are unitarily equivalent.** Let `L` be a space of states preserved by the
electric and by the magnetic term, for example all states or the physical states. There is a unitary
map from the Hilbert space of `L` in the picture of the link `ℓ`, the closure of `L` in `ℓ²` of the
configurations of the labels, to that of its image in `L²(G^E; ℂ^m)`; it extends `LGT.tensorCongr`
and carries the closure of the Hamiltonian into the closure of the Yang–Mills Hamiltonian. -/
theorem exists_unitary_picture (hw : ℓ.IsEquiv (gaugeLink D) w)
    (hT : IsColourBasis T) (hK : ∀ x, w (K x) = casimir T (w x))
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner (b.map w) f f') (ha : ∀ e, 0 < a e)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N))}
    (hE : ∀ ψ ∈ L, pictureElectric ℓ K Λ matter a ψ ∈ L)
    (hM : ∀ ψ ∈ L, pictureMagnetic ℓ Λ matter β plaq ψ ∈ L) :
    ∃ (hL : ∀ ψ ∈ L, pictureHamiltonian ℓ K Λ matter a β plaq ψ ∈ L)
      (hL' : ∀ ψ ∈ L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap,
        couplingHamiltonian Λ matter' T a β plaq ψ ∈
          L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap)
      (W : L2Closure (productBasis bM fun _ : E ↦ b) L ≃ₗᵢ[ℂ]
        StateSpace (fun v ↦ (bM v).map (z v)) μ hD
          (L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap)),
      (∀ x : L, W (toL2Closure (productBasis bM fun _ : E ↦ b) L x) =
        toStateSpace (fun v ↦ (bM v).map (z v)) μ hD _
          ⟨tensorCongr z (fun _ ↦ w) x, Submodule.mem_map_of_mem x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (closedOperator (fun v ↦ (bM v).map (z v)) μ hD
          (couplingHamiltonian Λ matter' T a β plaq) hL').graph ↔
        (u, v) ∈ (operatorOn (M := L) (toL2Closure (productBasis bM fun _ : E ↦ b) L)
          ((pictureHamiltonian ℓ K Λ matter a β plaq).restrict hL)).closure.graph := by
  have hE' : ∀ ψ ∈ L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap,
      (system Λ matter').electric (fun e ↦ (a e : ℂ) • casimir T) ψ ∈
        L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨_, hE ψ hψ, tensorCongr_pictureElectric hK ψ⟩
  have hM' : ∀ ψ ∈ L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap,
      magnetic Λ matter' β plaq ψ ∈ L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨_, hM ψ hψ, tensorCongr_pictureMagnetic hw ψ⟩
  obtain ⟨s, R, h⟩ := exists_isCompactResolvent_couplingHamiltonian (fun v ↦ (bM v).map (z v)) μ
    (hD := hD) matter' hU hT ha β plaq hE' hM'
  exact ⟨fun ψ hψ ↦ L.add_mem (hE ψ hψ) (hM ψ hψ), couplingHamiltonian_mem hE' hM',
    exists_unitary_closure (e := tensorCongr z (fun _ : E ↦ w))
      (fun ψ ↦ (tensorCongr_pictureHamiltonian hw hK ψ).symm) _ _ (denseRange_toL2Closure _ _)
      (denseRange_toStateSpace _ μ hD _)
      (fun x y ↦ by
        rw [inner_toStateSpace, inner_toL2Closure]
        exact latticeInner_tensorCongr hb _ _) h⟩

/-- `LGT.YangMills.exists_unitary_picture` for a space `L'` of states of the Yang–Mills theory that
is known to be the image of `L`, for example the physical states
(`LGT.map_tensorCongr_physical`). -/
theorem exists_unitary_picture_of_map_eq (hw : ℓ.IsEquiv (gaugeLink D) w)
    (hT : IsColourBasis T) (hK : ∀ x, w (K x) = casimir T (w x))
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner (b.map w) f f') (ha : ∀ e, 0 < a e)
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N))}
    {L' : Submodule ℂ ((⨂[ℂ] v, MM' v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hLL' : L.map (tensorCongr z (fun _ : E ↦ w)).toLinearMap = L')
    (hmem : ∀ ψ ∈ L, tensorCongr z (fun _ : E ↦ w) ψ ∈ L')
    (hE : ∀ ψ ∈ L, pictureElectric ℓ K Λ matter a ψ ∈ L)
    (hM : ∀ ψ ∈ L, pictureMagnetic ℓ Λ matter β plaq ψ ∈ L) :
    ∃ (hL : ∀ ψ ∈ L, pictureHamiltonian ℓ K Λ matter a β plaq ψ ∈ L)
      (hL' : ∀ ψ ∈ L', couplingHamiltonian Λ matter' T a β plaq ψ ∈ L')
      (W : L2Closure (productBasis bM fun _ : E ↦ b) L ≃ₗᵢ[ℂ]
        StateSpace (fun v ↦ (bM v).map (z v)) μ hD L'),
      (∀ x : L, W (toL2Closure (productBasis bM fun _ : E ↦ b) L x) =
        toStateSpace (fun v ↦ (bM v).map (z v)) μ hD L'
          ⟨tensorCongr z (fun _ ↦ w) x, hmem x x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (closedOperator (fun v ↦ (bM v).map (z v)) μ hD
          (couplingHamiltonian Λ matter' T a β plaq) hL').graph ↔
        (u, v) ∈ (operatorOn (M := L) (toL2Closure (productBasis bM fun _ : E ↦ b) L)
          ((pictureHamiltonian ℓ K Λ matter a β plaq).restrict hL)).closure.graph := by
  subst hLL'
  exact exists_unitary_picture hw hT hK hb ha hE hM

end Spectrum

end YangMills

end LGT

end
