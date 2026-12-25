/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaugeAction
import LGTLean.Models.PureFlux.Leakage
import LGTLean.Models.YangMills.LinkPicture
import LGTLean.Realization.FluxRepresentative

/-!
# The flux basis and the wave functions of the gauge field

The pure abelian gauge theory has two pictures in this library: the finitely supported functions of
the integer fluxes, with `E² = m²` diagonal and `U` a shift (`LGT.PureFlux.hermitianHamiltonian`),
and the representative functions on `G^E` in `L²(G^E)`, with `E²` the Casimir and `U` a
multiplication operator (`LGT.YangMills.couplingHamiltonian`). Let `c` be a unitary character of
infinite order of a compact group `G`, for `G = U(1)` the defining one. The **Fourier series**
`|l⟩ ↦ ∏_e c(u_e)^{l_e}` (`LGT.PureFlux.functionEquiv`)

* carries one Hamiltonian into the other (`LGT.PureFlux.functionEquiv_hermitianHamiltonian`): the
  electric energy `a_e m²/2` corresponds to `a_e E_e²`, with the generators normalized by
  `tr(T_a T_b) = δ_{ab}/2`;
* carries the inner product of `ℓ²(ℤ^E)` into that of `L²(G^E)`
  (`LGT.PureFlux.latticeInner_functionEquiv`);
* carries the wave functions of the fluxes with divergence `q`, the static charges `q`, onto the
  states that a gauge transformation `g` multiplies by `∏_v c(g_v)^{-q_v}`
  (`LGT.PureFlux.map_supported_divergence`); for `q = 0` these are the physical states
  (`LGT.PureFlux.map_supported_divergence_zero`).

Hence the min–max values of the two Hamiltonians agree (`LGT.PureFlux.minMaxValueOn_functionEquiv`)
and their closures are unitarily equivalent (`LGT.PureFlux.exists_unitary_functionEquiv`), on every
set of fluxes that the plaquettes preserve. The case of compact QED is in
`LGTLean/Examples/FluxPictureU1.lean`. Source: arXiv:1409.3085v2, lines 367–406, where the flux
basis is the basis of the irreducible representations of `U(1)`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux RepFunctions

variable {G : Type*} [Group G] {c : G →* ℂˣ} (hc : ∀ m : ℤ, c ^ m = 1 → m = 0)
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

section Algebra

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The Wilson loops of a transported system are the images of the original ones. -/
theorem map_wilsonLoop {𝕜 n 𝒜 𝒜' : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n 𝕜} [Ring 𝒜] [Algebra 𝕜 𝒜] [Ring 𝒜'] [Algebra 𝕜 𝒜'] {Λ : Lattice V E}
    {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
    [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] (S : GaugeSystem Λ D AL AM 𝒜) (φ : 𝒜 →ₐ[𝕜] 𝒜')
    {x : V} (p : Λ.Path x x) : (S.map φ).wilsonLoop p = φ (S.wilsonLoop p) := by
  rw [GaugeSystem.wilsonLoop, GaugeSystem.map_wilsonLine, GaugeSystem.wilsonLoop, Matrix.trace,
    Matrix.trace, map_sum]
  rfl

variable (V E) in
/-- **The Fourier series on the lattice**: the state of the fluxes `l` goes to the function
`∏_e c(u_e)^{l_e}`. -/
def functionEquiv :
    ((E → ℤ) →₀ ℂ) ≃ₗ[ℂ] (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (charRep c)) :=
  (fluxEquiv ℂ ℤ V E).symm ≪≫ₗ
    tensorCongr (fun _ ↦ Finsupp.uniqueLinearEquiv ℂ ℂ ()) fun _ ↦ fluxFunctionEquiv hc

omit [DecidableEq V] [DecidableEq E] in
theorem functionEquiv_single (l : E → ℤ) :
    functionEquiv hc V E (Finsupp.single l 1) =
      (PiTensorProduct.tprod ℂ fun _ ↦ 1) ⊗ₜ PiTensorProduct.tprod ℂ fun e ↦ charPow c (l e) := by
  rw [functionEquiv, LinearEquiv.trans_apply, fluxEquiv_symm_single, one_smul, tensorBasis]
  erw [tensorCongr_tprod]
  congr 2 <;> funext e <;> simp [Finsupp.uniqueLinearEquiv]

variable (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) [Fintype P] (β : P → ℂ) (a : E → ℝ)

omit [Fintype V] in
/-- The Hamiltonian of a link, transported along a homomorphism of algebras. -/
theorem map_pictureHamiltonian {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {N : Type*}
    [AddCommGroup N] [Module ℂ N] (ℓ : GaugeLink D (Module.End ℂ N)) (K : Module.End ℂ N)
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (φ : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, N)) →ₐ[ℂ] 𝒜) :
    φ (YangMills.pictureHamiltonian ℓ K Λ matter a β plaq) =
      ∑ e, (a e : ℂ) • ((GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).map φ).linkEmb e K +
        ∑ p, (β p • ((GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).map φ).wilsonLoop (plaq p).2 +
          star (β p) •
            ((GaugeSystem.tensor Λ (fun _ : E ↦ ℓ) matter).map φ).wilsonLoop
              (plaq p).2.reverse) := by
  simp only [YangMills.pictureHamiltonian, YangMills.pictureElectric, YangMills.pictureMagnetic,
    GaugeSystem.electric, map_add, map_sum, map_smul, map_wilsonLoop, GaugeSystem.map_linkEmb]

/-- The Hamiltonian in the flux basis is that of the link `LGT.AbelianFlux.integerLink` on the
tensor product of the link spaces. -/
theorem fluxEquiv_pictureHamiltonian (ψ : (⨂[ℂ] _ : V, (Unit →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤ →₀ ℂ))) :
    fluxEquiv ℂ ℤ V E (YangMills.pictureHamiltonian (integerLink c)
        (fluxOperator fun m : ℤ ↦ (m : ℂ) ^ 2 / 2) Λ (fun _ ↦ Matter.trivial (charRep c) _) a β plaq
          ψ) =
      hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ plaq β
        (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) (fluxEquiv ℂ ℤ V E ψ) := by
  have h : hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ plaq β
      (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) = ((fluxEquiv ℂ ℤ V E).conjAlgEquiv ℂ).toAlgHom
        (YangMills.pictureHamiltonian (integerLink c) (fluxOperator fun m : ℤ ↦ (m : ℂ) ^ 2 / 2) Λ
          (fun _ ↦ Matter.trivial (charRep c) _) a β plaq) := by
    have hK : ∀ e, (fluxOperator fun m : ℤ ↦ ((a e * ((m : ℝ) ^ 2 / 2) : ℝ) : ℂ)) =
        (a e : ℂ) • fluxOperator (𝕜 := ℂ) fun m : ℤ ↦ (m : ℂ) ^ 2 / 2 := fun e ↦
      Finsupp.lhom_ext fun m r ↦ by
        rw [LinearMap.smul_apply, fluxOperator, fluxOperator, diagEnd_single, diagEnd_single,
          Finsupp.smul_single, smul_eq_mul]
        congr 1
        push_cast
        ring
    rw [map_pictureHamiltonian]
    simp only [hermitianHamiltonian, hamiltonian, LocalNet.Interaction.hamiltonian,
      GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term,
      couplings, map_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Finset.sum_const_zero,
      zero_add, hK, withReverse, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, map_smul]
    rfl
  rw [h]
  refine (congrArg _ ?_ : _ = _).trans
    (LinearEquiv.conjAlgEquiv_apply_apply ℂ (fluxEquiv ℂ ℤ V E) _ _).symm
  rw [LinearEquiv.symm_apply_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (charRep c)}
  (hT : IsColourBasis T)

include hT in
/-- **The Fourier series carries the Hamiltonian of the flux basis into the Yang–Mills
Hamiltonian** `Σ_e a_e E_e² + Σ_p (β_p U_p + β̄_p U_p†)` of the group. -/
theorem functionEquiv_hermitianHamiltonian (x : (E → ℤ) →₀ ℂ) :
    functionEquiv hc V E (hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ plaq β
        (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) x) =
      YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq
        (functionEquiv hc V E x) := by
  obtain ⟨ψ, rfl⟩ := (fluxEquiv ℂ ℤ V E).surjective x
  rw [← fluxEquiv_pictureHamiltonian]
  simp only [functionEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact YangMills.tensorCongr_pictureHamiltonian (isEquiv_fluxFunctionEquiv hc)
    (casimir_fluxFunctionEquiv hc hT) ψ

end Algebra

section Gauge

variable (Λ : Lattice V E)

/-- **A gauge transformation multiplies the state of the fluxes** `l` by
`∏_v c(g_v)^{-div l(v)}`. -/
theorem gauge_functionEquiv_single (g : V → G) (l : E → ℤ) :
    ((YangMills.system Λ (YangMills.noMatter V (charRep c))).gauge g : Module.End ℂ _)
        (functionEquiv hc V E (Finsupp.single l 1)) =
      ((∏ v, (c (g v)) ^ (-Λ.divergence l v) : ℂˣ) : ℂ) •
        functionEquiv hc V E (Finsupp.single l 1) := by
  rw [functionEquiv_single]
  refine (GaugeSystem.tensor_gauge_tprod Λ _ _ g _ _).trans ?_
  have hl : ∀ e, ((gaugeLink (charRep c)).leftRight (g (Λ.src e), g (Λ.dst e)) :
      Module.End ℂ (Space (charRep c))) (charPow c (l e)) =
        (((integerPairing c (Multiplicative.ofAdd (l e)) (g (Λ.src e)))⁻¹ *
          integerPairing c (Multiplicative.ofAdd (l e)) (g (Λ.dst e)) : ℂˣ) : ℂ) •
            charPow c (l e) := fun e ↦ by
    have h1 : charPow c (l e) = fluxFunctionEquiv hc (Finsupp.single (l e) 1) := by simp
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp, h1,
      ← (isEquiv_fluxFunctionEquiv hc).right, ← (isEquiv_fluxFunctionEquiv hc).left]
    change fluxFunctionEquiv hc (diagEnd (fluxChar _ (g (Λ.src e))⁻¹)
      (diagEnd (fluxChar _ (g (Λ.dst e))) (Finsupp.single (l e) 1))) = _
    rw [diagEnd_single, diagEnd_single, fluxFunctionEquiv_single, mul_one]
    simp [fluxChar]
  have hprod : ∏ v, c (g v) ^ (-Λ.divergence l v) =
      ∏ e, ((integerPairing c (Multiplicative.ofAdd (l e)) (g (Λ.src e)))⁻¹ *
        integerPairing c (Multiplicative.ofAdd (l e)) (g (Λ.dst e))) := by
    rw [← FluxMatter.prod_pairing_neg_divergence]
    exact Finset.prod_congr rfl fun v _ ↦ by simp [integerPairing]
  simp only [hl, MultilinearMap.map_smul_univ, TensorProduct.tmul_smul]
  rw [hprod, Units.coe_prod]
  rfl

/-- The phases `∏_v c(g_v)^{-q_v}` of the static charges `q`. -/
def staticPhase (c : G →* ℂˣ) (q : V → ℤ) : (V → G) →* ℂˣ where
  toFun g := ∏ v, c (g v) ^ (-q v)
  map_one' := by simp
  map_mul' g h := by
    simp only [Pi.mul_apply, map_mul, _root_.mul_zpow, Finset.prod_mul_distrib]

omit [DecidableEq V] in
include hc in
theorem staticPhase_injective : Function.Injective (staticPhase (V := V) c) := by
  classical
  intro q q' h
  funext v
  have h1 : c ^ (q v - q' v) = 1 := by
    ext g : 1
    have h2 := DFunLike.congr_fun h (Function.update (1 : V → G) v g)
    have h3 : ∀ r : V → ℤ,
        staticPhase c r (Function.update (1 : V → G) v g) = c g ^ (-r v) := fun r ↦ by
      change ∏ w, c (Function.update (1 : V → G) v g w) ^ (-r w) = _
      rw [Finset.prod_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp)]
      simp
    rw [h3, h3, _root_.zpow_neg, _root_.zpow_neg, _root_.inv_inj] at h2
    rw [MonoidHom.zpow_apply, _root_.zpow_sub, h2, mul_inv_cancel, MonoidHom.one_apply]
  exact sub_eq_zero.1 (hc _ h1)

/-- **The static charges** `q`: the Fourier series carries the wave functions of the fluxes with
divergence `q` onto the states that a gauge transformation multiplies by `∏_v c(g_v)^{-q_v}`. -/
theorem map_supported_divergence (q : V → ℤ) :
    (Finsupp.supported ℂ ℂ {l : E → ℤ | Λ.divergence l = q}).map
        (functionEquiv hc V E).toLinearMap =
      sector (YangMills.system Λ (YangMills.noMatter V (charRep c))).gauge (staticPhase c q) := by
  ext ψ
  obtain ⟨x, rfl⟩ := (functionEquiv hc V E).surjective ψ
  have key : ∀ g, ((YangMills.system Λ (YangMills.noMatter V (charRep c))).gauge g :
      Module.End ℂ _) (functionEquiv hc V E x) = functionEquiv hc V E
        (diagEnd (fun l ↦ ((staticPhase c (Λ.divergence l) g : ℂˣ) : ℂ)) x) := fun g ↦ by
    induction x using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single l r =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, gauge_functionEquiv_single, map_smul,
        diagEnd_single, mul_one, ← Finsupp.smul_single_one _ (Units.val _),
        LinearEquiv.map_smul, LinearEquiv.map_smul]
      rfl
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_sector_iff,
    Finsupp.mem_supported]
  simp only [key, ← map_smul, (functionEquiv hc V E).injective.eq_iff]
  constructor
  · intro hx g
    ext l
    rw [diagEnd_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hl : x l = 0
    · simp [hl]
    · rw [show Λ.divergence l = q from hx (Finsupp.mem_support_iff.2 hl)]
  · intro hx l hl
    refine staticPhase_injective hc (MonoidHom.ext fun g ↦ Units.ext ?_)
    have h1 := DFunLike.congr_fun (hx g) l
    rw [diagEnd_apply, Finsupp.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hl) h1

/-- **The physical states** are the images of the wave functions of the divergence-free fluxes. -/
theorem map_supported_divergence_zero :
    (Finsupp.supported ℂ ℂ {l : E → ℤ | Λ.divergence l = 0}).map
        (functionEquiv hc V E).toLinearMap =
      (YangMills.system Λ (YangMills.noMatter V (charRep c))).physical := by
  rw [map_supported_divergence]
  have h : staticPhase c (0 : V → ℤ) = 1 := by
    ext g
    simp [staticPhase]
  rw [h]
  rfl

end Gauge

section Preserved

variable (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) [Fintype P] (β : P → ℂ) (a : E → ℝ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (charRep c)} (hT : IsColourBasis T)

/-- The Hamiltonian of the flux basis preserves a set of fluxes that the plaquettes preserve. -/
theorem hermitianHamiltonian_mem_supported {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S) (β : P → ℂ)
    (f : E → ℤ → ℝ) :
    ∀ x ∈ Finsupp.supported ℂ ℂ S, hermitianHamiltonian (integerPairing c) 1
      (integerPairing_one c) Λ plaq β f x ∈ Finsupp.supported ℂ ℂ S := by
  intro x hx
  rw [hermitianHamiltonian_eq]
  rw [Finsupp.supported_eq_span_single] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l, hl, rfl⟩ := h
    have hmem : ∀ l' ∈ S, ∀ r : ℂ, Finsupp.single l' r ∈
        Submodule.span ℂ ((fun i ↦ Finsupp.single i (1 : ℂ)) '' S) := fun l' h' r ↦ by
      rw [← Finsupp.smul_single_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l', h', rfl⟩)
    have hflow : ∀ p, (fun e ↦ (plaq p).2.flow e • (1 : ℤ)) = (plaq p).2.flow := fun p ↦ by
      funext e; simp
    rw [LinearMap.add_apply, LinearMap.sum_apply, diagEnd_single]
    refine Submodule.add_mem _ (hmem l hl _) (Submodule.sum_mem _ fun p _ ↦ ?_)
    rw [loopTerm, hflow, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      raise_single, lower_single]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _ (hS p l hl).1 _))
      (Submodule.smul_mem _ _ (hmem _ (hS p l hl).2 _))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

include hT in
theorem couplingHamiltonian_mem_map_supported {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S) (β : P → ℂ)
    (a : E → ℝ) :
    ∀ x ∈ (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap,
      YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq x ∈
        (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap := by
  rintro _ ⟨x, hx, rfl⟩
  have h : hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ plaq β
      (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) x ∈ Finsupp.supported ℂ ℂ S :=
    hermitianHamiltonian_mem_supported Λ plaq hS β _ x hx
  rw [LinearEquiv.coe_toLinearMap, ← functionEquiv_hermitianHamiltonian hc Λ plaq β a hT x]
  exact Submodule.mem_map_of_mem h

omit [Fintype P] in
include hT in
theorem electric_mem_map_supported [Finite P] {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S) :
    ∀ x ∈ (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap,
      (YangMills.system Λ (YangMills.noMatter V (charRep c))).electric
        (fun e ↦ (a e : ℂ) • casimir T) x ∈
          (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap := by
  have := Fintype.ofFinite P
  have h0 : YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a
      (fun _ : P ↦ 0) plaq = (YangMills.system Λ (YangMills.noMatter V (charRep c))).electric
        fun e ↦ (a e : ℂ) • casimir T := by
    rw [YangMills.couplingHamiltonian, Finset.sum_eq_zero fun p _ ↦ by
      rw [star_zero, zero_smul, zero_smul, add_zero], add_zero]
  rw [← h0]
  exact couplingHamiltonian_mem_map_supported hc Λ plaq hT hS _ a

omit [Fintype ι] in
include hT in
theorem magnetic_mem_map_supported [Finite ι] {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S) :
    ∀ x ∈ (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap,
      YangMills.magnetic Λ (YangMills.noMatter V (charRep c)) β plaq x ∈
        (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap := by
  have := Fintype.ofFinite ι
  have h1 : YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T (fun _ ↦ 0) β
      plaq = YangMills.magnetic Λ (YangMills.noMatter V (charRep c)) β plaq := by
    rw [YangMills.couplingHamiltonian, YangMills.magnetic, GaugeSystem.electric,
      Finset.sum_eq_zero fun e _ ↦ by rw [Complex.ofReal_zero, zero_smul, map_zero], zero_add]
  rw [← h1]
  exact couplingHamiltonian_mem_map_supported hc Λ plaq hT hS β _

end Preserved

section Hilbert

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (hD : Continuous (charRep c)) (hU : ∀ g, charRep c g ∈ unitaryGroup Unit ℂ)

omit [DecidableEq E] in
include hD hU in
/-- **The Fourier series is an isometry** of `ℓ²(ℤ^E)` and `L²(G^E)`. -/
theorem latticeInner_functionEquiv (x y : (E → ℤ) →₀ ℂ) :
    YangMills.latticeInner (YangMills.noMatterBasis V) μ (functionEquiv hc V E x)
      (functionEquiv hc V E y) = basisInner (fluxBasis ℤ E) x y := by
  classical
  have hb := haarInner_eq_basisInner_charPowBasis μ hc hD hU
  rw [YangMills.latticeInner_eq_basisInner _ μ hD hU hb]
  refine basisInner_map_of_basis (fluxBasis ℤ E) _ (functionEquiv hc V E).toLinearMap
    (f := fun l ↦ (fun _ ↦ (), l)) (φ := fun _ ↦ 1) (fun l l' h ↦ congrArg Prod.snd h)
    (fun _ ↦ by simp) (fun l ↦ ?_) x y
  rw [LinearEquiv.coe_toLinearMap, Finsupp.coe_basisSingleOne, functionEquiv_single,
    productBasis_apply, one_smul]
  simp [YangMills.noMatterBasis, charPowBasis_apply]

variable (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x) [Fintype P] (β : P → ℂ) (a : E → ℝ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (charRep c)} (hT : IsColourBasis T)

include hD hU hT in
/-- **The min–max values of the two pictures agree** on every space of wave functions of the
fluxes. -/
theorem minMaxValueOn_functionEquiv (L : Submodule ℂ ((E → ℤ) →₀ ℂ)) (k : ℕ) :
    YangMills.minMaxValue (YangMills.noMatterBasis V) μ
        (YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq)
        (L.map (functionEquiv hc V E).toLinearMap) k =
      minMaxValueOn (fluxBasis ℤ E) (hermitianHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ plaq β fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) L k := by
  have hi : ∀ Ψ Φ, YangMills.latticeInner (YangMills.noMatterBasis V) μ Ψ Φ =
      basisInner ((fluxBasis ℤ E).map (functionEquiv hc V E)) Ψ Φ := fun Ψ Φ ↦ by
    obtain ⟨x, rfl⟩ := (functionEquiv hc V E).surjective Ψ
    obtain ⟨y, rfl⟩ := (functionEquiv hc V E).surjective Φ
    rw [latticeInner_functionEquiv hc μ hD hU, basisInner_map]
  rw [YangMills.minMaxValue, minMaxValueOn, ← minMaxBoundsOn_map (e := functionEquiv hc V E)
    fun x ↦ (functionEquiv_hermitianHamiltonian hc Λ plaq β a hT x).symm]
  simp only [YangMills.rayleighBounds, minMaxBoundsOn, hi]

variable [μ.IsOpenPosMeasure]

include hU hT in
/-- **The flux basis and the wave functions of the gauge field are unitarily equivalent.** Let `S`
be a set of fluxes that the plaquettes preserve, for example all fluxes or those with given static
charges. A unitary map from the closure of the wave functions of `S` in `ℓ²(ℤ^E)` onto the closure
of their Fourier series in `L²(G^E)` extends the Fourier series and carries the closure of the
Hamiltonian of the flux basis into the closure of the Yang–Mills Hamiltonian. -/
theorem exists_unitary_functionEquiv (ha : ∀ e, 0 < a e) {S : Set (E → ℤ)}
    (hS : ∀ p, ∀ l ∈ S, l + (plaq p).2.flow ∈ S ∧ l - (plaq p).2.flow ∈ S) :
    ∃ (hL : ∀ x ∈ Finsupp.supported ℂ ℂ S, hermitianHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ plaq β (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) x ∈
          Finsupp.supported ℂ ℂ S)
      (hL' : ∀ x ∈ (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap,
        YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq x ∈
          (Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap)
      (W : L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) ≃ₗᵢ[ℂ]
        YangMills.StateSpace (YangMills.noMatterBasis V) μ hD
          ((Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap)),
      (∀ x : Finsupp.supported ℂ ℂ S, W (toL2Closure (fluxBasis ℤ E) _ x) =
        YangMills.toStateSpace (YangMills.noMatterBasis V) μ hD _
          ⟨functionEquiv hc V E x, Submodule.mem_map_of_mem x.property⟩) ∧
      ∀ u v, (W u, W v) ∈ (YangMills.closedOperator (YangMills.noMatterBasis V) μ hD
          (YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq)
          hL').graph ↔
        (u, v) ∈ (operatorOn (M := Finsupp.supported ℂ ℂ S)
          (toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S))
          ((hermitianHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ plaq β
            fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)).restrict hL)).closure.graph := by
  have hE := electric_mem_map_supported hc Λ plaq a hT hS
  have hM := magnetic_mem_map_supported hc Λ plaq β hT hS
  obtain ⟨s, R, h⟩ := YangMills.exists_isCompactResolvent_couplingHamiltonian
    (YangMills.noMatterBasis V) μ (hD := hD) (YangMills.noMatter V (charRep c)) hU hT ha β plaq
    hE hM
  have hL : ∀ x ∈ Finsupp.supported ℂ ℂ S, hermitianHamiltonian (integerPairing c) 1
      (integerPairing_one c) Λ plaq β (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) x ∈
        Finsupp.supported ℂ ℂ S := hermitianHamiltonian_mem_supported Λ plaq hS β _
  have he : ∀ x, YangMills.couplingHamiltonian Λ (YangMills.noMatter V (charRep c)) T a β plaq
      (functionEquiv hc V E x) = functionEquiv hc V E (hermitianHamiltonian (integerPairing c) 1
        (integerPairing_one c) Λ plaq β (fun e m ↦ a e * ((m : ℝ) ^ 2 / 2)) x) := fun x ↦
    (functionEquiv_hermitianHamiltonian hc Λ plaq β a hT x).symm
  have hi : ∀ x y : Finsupp.supported ℂ ℂ S,
      ⟪YangMills.toStateSpace (YangMills.noMatterBasis V) μ hD
          ((Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap)
          ⟨functionEquiv hc V E x, Submodule.mem_map_of_mem x.property⟩,
        YangMills.toStateSpace (YangMills.noMatterBasis V) μ hD
          ((Finsupp.supported ℂ ℂ S).map (functionEquiv hc V E).toLinearMap)
          ⟨functionEquiv hc V E y, Submodule.mem_map_of_mem y.property⟩⟫_ℂ =
        ⟪toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) x,
          toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) y⟫_ℂ := fun x y ↦ by
    rw [YangMills.inner_toStateSpace, inner_toL2Closure, latticeInner_functionEquiv hc μ hD hU]
  exact ⟨hL, YangMills.couplingHamiltonian_mem hE hM, exists_unitary_closure he hL _
    (denseRange_toL2Closure _ _) (YangMills.denseRange_toStateSpace _ μ hD _) hi h⟩

end Hilbert

end PureFlux

end LGT

end
