/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BrokenString

/-!
# The energy of quark matter at strong coupling

A compact gauge theory with fermions of the masses `m_v` of either sign, on any finite lattice of
bounded degree and without a cutoff. Let `𝒩` be the number of the fermions, and `n₀` its value in
the state in which the vertices with a negative mass are filled and the others empty. A chemical
potential `μ` is a shift of the masses, `H(m) - μ 𝒩 = H(m - μ)`
(`LGT.YangMills.massiveHamiltonian_sub`). If the couplings are small in comparison with the energy
of a link and with all `|m_v - μ|`, the lowest energy is attained on the gauge-invariant states with
the fermion number of the product state for the masses `m - μ`
(`LGT.YangMills.minMaxValueOn_numberSector`). Comparing two values of `μ` bounds the lowest energy
for a given number of fermions from below
(`LGT.YangMills.add_mul_le_re_of_mem_numberSector`) and, for the numbers that occur as ground
states, from above (`LGT.YangMills.minMaxValueOn_numberSector_le`). For `SU(N)` with a staggered mass see
`LGTLean/Examples/BaryonOnset.lean`.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

section Number

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ}

variable (D Λ m) in
/-- The number of the fermions. -/
def fermionNumber : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  ∑ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v (totalNumber n)

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}

theorem fermionNumber_productBasis (q : (V → Finset n) × (E → κ)) :
    fermionNumber D Λ m (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) =
      ((∑ v, (q.1 v).card : ℕ) : ℂ) • productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q := by
  rw [fermionNumber, LinearMap.sum_apply, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h := matterEmb_productBasis Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
    (fun _ ↦ basis n) (fun _ ↦ b) v (A := totalNumber n) (w := fun s : Finset n ↦ s.card)
    (fun s ↦ by rw [totalNumber_basis, Complex.ofReal_natCast]) q
  rwa [Complex.ofReal_natCast] at h

/-- The number of the fermions is gauge invariant. -/
theorem commute_gauge_fermionNumber (g : V → G) :
    Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val (fermionNumber D Λ m) :=
  Commute.sum_right _ _ _ fun v _ ↦ commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    ((system Λ fun v ↦ massiveMatter D (m v)).conj_gauge_matterEmb_of_mem_invariants g v
      (Matter.mem_twist_invariants _ _ (totalNumber_mem_invariants D)))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {a : E → ℝ} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}

/-- The hopping terms preserve the number of the fermions. -/
theorem commute_fermionNumber_fermionHopping {x y : V} (p : Λ.Path x y) :
    Commute (fermionNumber D Λ m)
      ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p) := by
  have h := (system Λ fun v ↦ massiveMatter D (m v)).matterNumber_mul_fermionHopping
    (fun _ ↦ parity) (fun _ ↦ totalNumber n) (fun _ ↦ commute_totalNumber_parity)
    (fun _ i ↦ totalNumber_mul_cdag i) (fun _ i ↦ totalNumber_mul_c i) (fun _ ↦ (1 : ℂ)) p
  simp only [one_smul, sub_self, map_zero, add_zero] at h
  exact h

/-- Every term of the Hamiltonian preserves the number of the fermions. -/
theorem commute_fermionNumber_fermionicTerm (t : E ⊕ V ⊕ (P ⊕ P) ⊕ (E ⊕ E)) :
    Commute (fermionNumber D Λ m)
      ((massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) t) := by
  rcases t with e | v | p | (e | e)
  · exact Commute.sum_left _ _ _ fun v _ ↦
      ((system Λ fun v ↦ massiveMatter D (m v)).link_matter_commute e v _ _).symm
  · refine Commute.sum_left _ _ _ fun w _ ↦ ?_
    by_cases h : w = v
    · subst h
      refine Commute.map ?_ ((system Λ fun v ↦ massiveMatter D (m v)).matterEmb w)
      change Commute _ ((m w : ℂ) • oneBody 1)
      rw [oneBody_one_eq_totalNumber]
      exact (Commute.refl _).smul_right _
    · exact (system Λ fun v ↦ massiveMatter D (m v)).matter_commute h _ _
  · exact Commute.smul_right (Commute.sum_right _ _ _ fun j _ ↦ Commute.sum_left _ _ _ fun v _ ↦
      (system Λ fun v ↦ massiveMatter D (m v)).commute_matterEmb_wilsonLine v _ _ _ _) _
  · exact (commute_fermionNumber_fermionHopping _).smul_right _
  · exact (commute_fermionNumber_fermionHopping _).smul_right _

theorem commute_fermionNumber_electric_add_mass : Commute (fermionNumber D Λ m)
    (∑ e, (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e
        ((massiveCouplings Λ hT a β plaq m ε).electric e) +
      ∑ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v
        ((massiveCouplings Λ hT a β plaq m ε).mass v)) :=
  (Commute.sum_right _ _ _ fun e _ ↦ commute_fermionNumber_fermionicTerm (.inl e)).add_right
    (Commute.sum_right _ _ _ fun v _ ↦ commute_fermionNumber_fermionicTerm (.inr (.inl v)))

theorem commute_fermionNumber_couplings : Commute (fermionNumber D Λ m)
    (∑ i, (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) (.inr (.inr i))) :=
  Commute.sum_right _ _ _ fun i _ ↦ commute_fermionNumber_fermionicTerm (.inr (.inr i))

variable (D b) in
/-- The projection onto the states with `N₀` fermions. -/
def numberProj (N₀ : ℕ) : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  diagonalEnd (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b))
    fun q ↦ if ∑ v, (q.1 v).card = N₀ then 1 else 0

theorem numberProj_mul_self (N₀ : ℕ) :
    numberProj D b N₀ * numberProj (V := V) (E := E) (n := n) D b N₀ = numberProj D b N₀ :=
  (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)).ext fun q ↦ by
    rw [mul_apply_eq_comp, numberProj, diagonalEnd_basis, map_smul, diagonalEnd_basis, smul_smul]
    split_ifs <;> simp

theorem isAdjoint_numberProj (N₀ : ℕ) :
    IsAdjoint (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)) (numberProj D b N₀)
      (numberProj D b N₀) :=
  isAdjoint_of_eigenbasis (ev := fun q ↦ if ∑ v, (q.1 v).card = N₀ then 1 else 0) _ fun q ↦ by
    rw [numberProj, diagonalEnd_basis]
    split_ifs <;> simp

/-- An operator that preserves the number of the fermions commutes with the projections. -/
theorem commute_numberProj {X : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hX : Commute (fermionNumber D Λ m) X) (N₀ : ℕ) : Commute (numberProj D b N₀) X := by
  set B := productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) with hB
  have h0 : fermionNumber D Λ m = diagonalEnd B fun q ↦ ((∑ v, (q.1 v).card : ℕ) : ℂ) :=
    B.ext fun q ↦ by rw [diagonalEnd_basis, hB, fermionNumber_productBasis]
  refine B.ext fun q ↦ B.repr.injective (Finsupp.ext fun q' ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, numberProj, repr_diagonalEnd, diagonalEnd_basis,
    map_smul, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h1 : B.repr (X (B q)) q' = 0
  · rw [h1, mul_zero, mul_zero]
  · have h2 := congrArg (fun f ↦ B.repr f q') (LinearMap.congr_fun hX.eq (B q))
    beta_reduce at h2
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h0, repr_diagonalEnd, diagonalEnd_basis, map_smul,
      LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    have h3 : ∑ v, (q'.1 v).card = ∑ v, (q.1 v).card := by
      exact_mod_cast mul_right_cancel₀ h1 h2
    rw [h3]

/-- The states with `N₀` fermions. -/
theorem fermionNumber_apply_of_numberProj {N₀ : ℕ}
    {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    numberProj D b N₀ Ψ = Ψ ↔ fermionNumber D Λ m Ψ = (N₀ : ℂ) • Ψ := by
  set B := productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) with hB
  have h0 : fermionNumber D Λ m = diagonalEnd B fun q ↦ ((∑ v, (q.1 v).card : ℕ) : ℂ) :=
    B.ext fun q ↦ by rw [diagonalEnd_basis, hB, fermionNumber_productBasis]
  have h1 : (∀ q, B.repr Ψ q ≠ 0 → ∑ v, (q.1 v).card = N₀) ↔ numberProj D b N₀ Ψ = Ψ := by
    rw [← B.repr.injective.eq_iff, Finsupp.ext_iff]
    refine forall_congr' fun q ↦ ?_
    rw [numberProj, repr_diagonalEnd]
    by_cases h : ∑ v, (q.1 v).card = N₀ <;> simp [h, eq_comm]
  rw [← h1, ← B.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun q ↦ ?_
  rw [h0, repr_diagonalEnd, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : B.repr Ψ q = 0
  · simp [h]
  · rw [mul_left_inj' h]
    exact ⟨fun h1 ↦ by exact_mod_cast h1 h, fun h1 _ ↦ by exact_mod_cast h1⟩

end Number

section Sector

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ} [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  {hT : IsColourBasis T} {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {ε : E → ℂ}
  {κ : Type u} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}

variable (n) in
/-- The number of the fermions in the state in which the vertices with a negative mass are filled
and the others are empty. -/
def vacuumNumber (m : V → ℝ) : ℕ := ∑ v, (massiveVacuum n (m v)).card

variable (D Λ m) in
/-- The gauge-invariant states with `N₀` fermions. -/
def numberSector (N₀ : ℕ) :
    Submodule ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  (system Λ fun v ↦ massiveMatter D (m v)).physical ⊓
    LinearMap.ker (fermionNumber D Λ m - (N₀ : ℂ) • 1)

/-- A state with `N₀` fermions remains gauge invariant under the projection. -/
theorem numberProj_mem_physical {N₀ : ℕ} {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΨ : Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical) :
    numberProj D b N₀ Ψ ∈ (system Λ fun v ↦ massiveMatter D (m v)).physical := by
  rw [GaugeSystem.mem_physical_iff] at hΨ ⊢
  intro g
  have h1 := LinearMap.congr_fun (commute_numberProj (b := b)
    (commute_gauge_fermionNumber (D := D) (Λ := Λ) (m := m) g).symm N₀).eq Ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨ] at h1
  exact h1.symm

/-- The projection onto the gauge-invariant states with `N₀` fermions. -/
theorem exists_projection_numberSector
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (m : V → ℝ) (N₀ : ℕ) :
    ∃ Q : Module.End ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Q Q ∧ Q * Q = Q ∧
      LinearMap.range Q = numberSector D Λ m N₀ ∧
      ∀ B, IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) B B →
        (∀ g, Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val B) →
        Commute (fermionNumber D Λ m) B → Commute Q B := by
  obtain ⟨R, hR, hR2, hRr, hRx, hRc⟩ := exists_projection_physical (Λ := Λ) (fun _ ↦ basis n) μ
    (fun v ↦ massiveMatter D (m v)) hD hU hb
  have hA := isAdjoint_numberProj (V := V) (E := E) (n := n) (D := D) (b := b) N₀
  have hRA : Commute R (numberProj D b N₀) := hRc _ hA fun _ ↦ numberProj_mem_physical
  obtain ⟨h1, h2, h3⟩ := projection_mul_mul hR hA hA hR2 (numberProj_mul_self N₀)
    (numberProj_mul_self N₀) hRA hRA (Commute.refl _)
  have h5 : ∀ B, IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) B B →
      (∀ g, Commute ((system Λ fun v ↦ massiveMatter D (m v)).gauge g).val B) → Commute R B :=
    fun B hB hBg ↦ hRc B hB fun Ψ hΨ ↦ mem_physical_of_commute_gauge hBg hΨ
  refine ⟨_, h1, h2, ?_, fun B hB hBg hBn ↦ (h5 B hB hBg).mul_left
    ((commute_numberProj hBn N₀).mul_left (commute_numberProj hBn N₀))⟩
  ext Ψ
  rw [h3, numberSector, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    ← hRr]
  have h4 : numberProj D b N₀ Ψ = Ψ ↔
      fermionNumber D Λ m Ψ = ((N₀ : ℂ) • 1 : Module.End ℂ _) Ψ :=
    fermionNumber_apply_of_numberProj
  refine and_congr ⟨fun h ↦ ⟨Ψ, h⟩, fun ⟨Φ, h⟩ ↦ ?_⟩ ((and_self_iff).trans h4)
  rw [← h, ← mul_apply_eq_comp, hR2]

/-- The product state lies in its number sector. -/
theorem vacuum_mem_numberSector {κ : Type*} {b : Module.Basis κ ℂ (Space D)} (o : κ)
    (h : productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o) ∈
        (system Λ fun v ↦ massiveMatter D (m v)).physical) :
    productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b)
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o) ∈ numberSector D Λ m (vacuumNumber n m) := by
  refine Submodule.mem_inf.2 ⟨h, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, fermionNumber_productBasis, LinearMap.smul_apply,
    one_apply_eq_self]
  exact sub_self _

/-- **The ground state at strong coupling has the number of fermions of the product state**: the
lowest energy is that of the gauge-invariant states with this number. -/
theorem minMaxValueOn_numberSector {a : E → ℝ} {c Δ v : ℝ} {k d : ℕ}
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v k d) :
    numberSector D Λ m (vacuumNumber n m) ≠ ⊥ ∧
    minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m) (numberSector D Λ m (vacuumNumber n m)) 0 =
      minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m) ⊤ 0 := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ (hK.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hb.casimir_eq hb.ev_vacuum hb.le_ev
    hK.isWeak.gap_pos.le hK.link_gap.pos hK.electric_eq hK.le_link hK.site
  have hH := hS.isAdjoint_sum_couplings hK.isHermitian
  have hτ : ∀ v, parity ∈ (massiveMatter D (m v)).invariants := fun v ↦
    (isJWString_massiveMatter m v).mem_invariants
  obtain ⟨Q, hQ, hQ2, hQr, hQc⟩ := exists_projection_numberSector (Λ := Λ) hb.haarInner_eq m
    (vacuumNumber n m)
  have hmem := vacuum_mem_numberSector (Λ := Λ) (b := b) o
    (productBasis_vacuum_mem_physical (Λ := Λ) (b := b) hb.vacuum hK.site)
  have hvac := (LinearMap.IsIdempotentElem.mem_range_iff hQ2).1 (hQr ▸ hmem)
  have h1 := hQc _ (isAdjoint_electric_add_mass hg)
    (fun g ↦ commute_gauge_electric_add_mass _ hτ g) commute_fermionNumber_electric_add_mass
  have h2 := hQc _ hH (fun g ↦ commute_gauge_couplings _ hτ g) commute_fermionNumber_couplings
  rw [← hQr]
  refine ⟨fun h0 ↦ ?_, hK.isWeak.minMaxValueOn_range_eq hS hg hH hQ hQ2 h1 h2 hvac⟩
  rw [← hQr, h0] at hmem
  exact (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).ne_zero _
    ((Submodule.mem_bot ℂ).1 hmem)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
theorem siteMap_id : siteMap (𝕜 := ℂ) (fun _ : E ↦ Space D)
    (fun _ : V ↦ (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) = LinearMap.id := by
  rw [siteMap, PiTensorProduct.map_id, LinearMap.rTensor_id]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The hopping terms do not depend on the gauge action on the fermions. -/
theorem fermionHopping_congr (m m' : V → ℝ) {x y : V} (p : Λ.Path x y) :
    (system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p =
      (system Λ fun v ↦ massiveMatter D (m' v)).fermionHopping (fun _ ↦ parity) p := by
  have h := fermionHopping_comp_dressedSiteMap Λ (fun _ : E ↦ gaugeLink D)
    (matter := fun v ↦ massiveMatter D (m' v)) (matter' := fun v ↦ massiveMatter D (m v))
    (τ := fun _ ↦ parity) (τ' := fun _ ↦ parity) (σ := fun _ ↦ 1) (s := fun _ ↦ LinearMap.id)
    (fun v ↦ by simp [signScalar]) rfl rfl ((isJWString_massiveMatter m' x).anticomm_ψdag)
    ((isJWString_massiveMatter m' y).anticomm_ψ) (fun _ ↦ rfl) (fun _ ↦ rfl) p
  have h2 : dressedSite (fun _ : V ↦ parity) (fun _ ↦ 1)
      (fun _ : V ↦ (LinearMap.id : Fock n →ₗ[ℂ] Fock n)) = fun _ ↦ LinearMap.id :=
    funext fun v ↦ by
      rw [dressedSite, Finset.prod_const_one]
      rfl
  rw [h2, siteMap_id, LinearMap.comp_id, LinearMap.id_comp] at h
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] in
/-- The Wilson loops do not depend on the gauge action on the fermions. -/
theorem wilsonLoop_congr (m m' : V → ℝ) {x : V} (p : Λ.Path x x) :
    (system Λ fun v ↦ massiveMatter D (m v)).wilsonLoop p =
      (system Λ fun v ↦ massiveMatter D (m' v)).wilsonLoop p := by
  have h := wilsonLoop_comp_siteMap Λ (fun _ : E ↦ gaugeLink D) (fun v ↦ massiveMatter D (m' v))
    (fun v ↦ massiveMatter D (m v)) (fun _ ↦ LinearMap.id) p
  rw [siteMap_id, LinearMap.comp_id, LinearMap.id_comp] at h
  exact h

/-- **A chemical potential is a shift of the masses**: `H(m - s) = H(m) - s 𝒩`. -/
theorem massiveHamiltonian_sub {a : E → ℝ} (s : ℝ) :
    massiveHamiltonian hT β plaq ε a (fun v ↦ m v - s) =
      massiveHamiltonian hT β plaq ε a m - (s : ℂ) • fermionNumber D Λ m := by
  have hv : ∀ v, (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε).fermionicTerm
      (fun _ ↦ parity) (.inr (.inl v)) =
      (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) (.inr (.inl v)) -
        (s : ℂ) • (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v (totalNumber n) :=
    fun v ↦ by
      change (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v
        (((m v - s : ℝ) : ℂ) • oneBody 1) =
          (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v ((m v : ℂ) • oneBody 1) - _
      rw [oneBody_one_eq_totalNumber, Complex.ofReal_sub, sub_smul, map_sub, map_smul, map_smul]
  rw [massiveHamiltonian, massiveHamiltonian, KogutSusskind.fermionicHamiltonian,
    KogutSusskind.fermionicHamiltonian, fermionNumber, Finset.smul_sum]
  simp only [Fintype.sum_sum_type, hv, Finset.sum_sub_distrib]
  have h1 : ∀ e, (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε).fermionicTerm
      (fun _ ↦ parity) (.inl e) =
      (massiveCouplings Λ hT a β plaq m ε).fermionicTerm (fun _ ↦ parity) (.inl e) := fun e ↦ rfl
  have h2 : ∀ q, (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε).fermionicTerm
      (fun _ ↦ parity) (.inr (.inr (.inl q))) = (massiveCouplings Λ hT a β plaq m ε).fermionicTerm
        (fun _ ↦ parity) (.inr (.inr (.inl q))) := fun q ↦
    congrArg (_ • ·) (wilsonLoop_congr _ m _)
  have h3 : ∀ q, (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε).fermionicTerm
      (fun _ ↦ parity) (.inr (.inr (.inr q))) = (massiveCouplings Λ hT a β plaq m ε).fermionicTerm
        (fun _ ↦ parity) (.inr (.inr (.inr q))) := fun q ↦
    congrArg (_ • ·) (fermionHopping_congr _ m _)
  simp only [h1, h2, h3]
  abel

/-! ### The energies of the number sectors -/

/-- For a group of matrices of determinant one the gauge-invariant states do not depend on the
masses. -/
theorem numberSector_congr (hdet : ∀ g, (D g).det = 1) (m m' : V → ℝ) (N₀ : ℕ) :
    numberSector D Λ m N₀ = numberSector D Λ m' N₀ := by
  have h : (fun v ↦ massiveMatter D (m v)) = fun v ↦ massiveMatter D (m' v) :=
    funext fun v ↦ (massiveMatter_eq_matter D hdet _).trans (massiveMatter_eq_matter D hdet _).symm
  rw [numberSector, numberSector, fermionNumber, fermionNumber, h]

/-- On the states with `N₀` fermions a chemical potential is a constant. -/
theorem re_basisInner_massiveHamiltonian_sub {a : E → ℝ} (s : ℝ) {N₀ : ℕ}
    {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ numberSector D Λ m N₀) :
    (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε a (fun v ↦ m v - s) Ψ)).re =
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε a m Ψ)).re -
        s * N₀ * (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re := by
  have h1 : fermionNumber D Λ m Ψ = (N₀ : ℂ) • Ψ := by
    have h2 := (Submodule.mem_inf.1 hΨ).2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    exact h2
  have h3 : (s : ℂ) * (N₀ : ℂ) = ((s * N₀ : ℝ) : ℂ) := by push_cast; rfl
  rw [massiveHamiltonian_sub, LinearMap.sub_apply, LinearMap.smul_apply, h1, smul_smul, h3, map_sub,
    map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- **The energy of additional fermions**: if the couplings are weak for the masses `m` and
`m - s`, and the vertices with a negative mass are as many for both, then on the gauge-invariant
states with `N₀` fermions `⟨Ψ, H Ψ⟩ ≥ (E₀ + s (N₀ - n₀)) ‖Ψ‖²`, `n₀` the number in the ground
state. -/
theorem add_mul_le_re_of_mem_numberSector {a : E → ℝ} {c Δ v c' Δ' v' s : ℝ} {k d k' d' : ℕ}
    (hdet : ∀ g, (D g).det = 1) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v k d)
    (hK' : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x - s))
      (fun _ s ↦ (-1) ^ s.card) (fun x r ↦ (m x - s) * r.card) a c' Δ' v' k' d')
    (hb' : IsLinkBasis μ hD hU T b ev o c')
    (hs : vacuumNumber n (fun v ↦ m v - s) = vacuumNumber n m) {N₀ : ℕ}
    {Ψ : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hΨ : Ψ ∈ numberSector D Λ m N₀) :
    (minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m) ⊤ 0 + s * (N₀ - vacuumNumber n m)) *
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ Ψ).re ≤
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ
        (massiveHamiltonian hT β plaq ε a m Ψ)).re := by
  have hlow : ∀ (m₁ : V → ℝ), ∃ c₀ : ℝ, ∀ Φ, c₀ * (basisInner (productBasis (fun _ : V ↦ basis n)
      fun _ : E ↦ b) Φ Φ).re ≤ (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ
        (massiveHamiltonian hT β plaq ε a m₁ Φ)).re := fun m₁ ↦
    exists_mul_le_fermionicHamiltonian (Λ := Λ) (K := massiveCouplings Λ hT a β plaq m₁ ε) μ
      hb.haarInner_eq hb.casimir_eq (fun k ↦ by
        by_cases hk : k = o
        · rw [hk, hb.ev_vacuum]
        · exact hK.link_gap.pos.le.trans (hb.le_ev k hk)) (fun _ ↦ rfl)
      (fun e ↦ (pos_of_mul_pos_left (hK.isWeak.gap_pos.trans_le (hK.le_link e))
        hK.link_gap.pos.le).le) fun v ↦ isFermionSite_massiveMatter D (m₁ v)
  obtain ⟨c₀, hc₀⟩ := hlow m
  obtain ⟨c₁, hc₁⟩ := hlow fun v ↦ m v - s
  -- the lowest energy for the shifted masses
  have h1 : minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a m) ⊤ 0 - s * vacuumNumber n m ≤
        minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
          (massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) ⊤ 0 := by
    obtain ⟨h2, h3⟩ := minMaxValueOn_numberSector hb' hK'
    rw [← h3]
    obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 h2
    refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀)
      (finrank_span_singleton hΦ₀0)) fun e he ↦ le_of_mem_minMaxBoundsOn (fun Φ hΦ ↦ ?_) he
    rw [numberSector_congr hdet _ m, hs] at hΦ
    rw [re_basisInner_massiveHamiltonian_sub s hΦ]
    have h4 := minMaxValueOn_zero_mul_le (fun Φ _ ↦ hc₀ Φ) (Submodule.mem_top (x := Φ))
    linarith
  have h2 := minMaxValueOn_zero_mul_le (fun Φ _ ↦ hc₁ Φ) (Submodule.mem_top (x := Ψ))
  rw [re_basisInner_massiveHamiltonian_sub s hΨ] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (re_basisInner_self_nonneg
    (b := productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Ψ)
  linarith

/-- **The energy of the ground state for a chemical potential `s`**, as a state of the theory
without one: with `n₁` the number of its fermions, the lowest energy with `n₁` fermions is at most
`E₀ + s (n₁ - n₀)`. -/
theorem minMaxValueOn_numberSector_le {a : E → ℝ} {c Δ v c' Δ' v' s : ℝ} {k d k' d' : ℕ}
    (hdet : ∀ g, (D g).det = 1) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v k d)
    (hK' : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq (fun v ↦ m v - s) ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x - s))
      (fun _ s ↦ (-1) ^ s.card) (fun x r ↦ (m x - s) * r.card) a c' Δ' v' k' d')
    (hb' : IsLinkBasis μ hD hU T b ev o c') :
    numberSector D Λ m (vacuumNumber n fun v ↦ m v - s) ≠ ⊥ ∧
    minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m)
        (numberSector D Λ m (vacuumNumber n fun v ↦ m v - s)) 0 ≤
      minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m) ⊤ 0 +
          s * ((vacuumNumber n fun v ↦ m v - s) - vacuumNumber n m) := by
  set n₁ := vacuumNumber n fun v ↦ m v - s with hn₁
  have hlow : ∀ (m₁ : V → ℝ), ∃ c₀ : ℝ, ∀ Φ, c₀ * (basisInner (productBasis (fun _ : V ↦ basis n)
      fun _ : E ↦ b) Φ Φ).re ≤ (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ
        (massiveHamiltonian hT β plaq ε a m₁ Φ)).re := fun m₁ ↦
    exists_mul_le_fermionicHamiltonian (Λ := Λ) (K := massiveCouplings Λ hT a β plaq m₁ ε) μ
      hb.haarInner_eq hb.casimir_eq (fun k ↦ by
        by_cases hk : k = o
        · rw [hk, hb.ev_vacuum]
        · exact hK.link_gap.pos.le.trans (hb.le_ev k hk)) (fun _ ↦ rfl)
      (fun e ↦ (pos_of_mul_pos_left (hK.isWeak.gap_pos.trans_le (hK.le_link e))
        hK.link_gap.pos.le).le) fun v ↦ isFermionSite_massiveMatter D (m₁ v)
  obtain ⟨c₀, hc₀⟩ := hlow m
  obtain ⟨c₁, hc₁⟩ := hlow fun v ↦ m v - s
  obtain ⟨h2, h3⟩ := minMaxValueOn_numberSector hb hK
  obtain ⟨h4, h5⟩ := minMaxValueOn_numberSector hb' hK'
  rw [numberSector_congr hdet _ m, ← hn₁] at h4 h5
  refine ⟨h4, ?_⟩
  have h6 : minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a m) (numberSector D Λ m n₁) 0 - s * n₁ ≤
        minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
          (massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) (numberSector D Λ m n₁) 0 := by
    obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 h4
    refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀)
      (finrank_span_singleton hΦ₀0)) fun e he ↦ le_of_mem_minMaxBoundsOn (fun Φ hΦ ↦ ?_) he
    rw [re_basisInner_massiveHamiltonian_sub s hΦ]
    have h7 := minMaxValueOn_zero_mul_le (fun Φ _ ↦ hc₀ Φ) hΦ
    linarith
  have h7 : minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) ⊤ 0 + s * vacuumNumber n m ≤
        minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
          (massiveHamiltonian hT β plaq ε a m) (numberSector D Λ m (vacuumNumber n m)) 0 := by
    obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 h2
    refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀)
      (finrank_span_singleton hΦ₀0)) fun e he ↦ le_of_mem_minMaxBoundsOn (fun Φ hΦ ↦ ?_) he
    have h8 := minMaxValueOn_zero_mul_le (fun Φ _ ↦ hc₁ Φ) (Submodule.mem_top (x := Φ))
    rw [re_basisInner_massiveHamiltonian_sub s hΦ] at h8
    linarith
  rw [h3] at h7
  rw [h5] at h6
  linarith

/-- The energies for all masses are bounded below. -/
theorem bddBelow_minMaxBoundsOn_massiveHamiltonian {a : E → ℝ} {c Δ v : ℝ} {k d : ℕ}
    (hb : IsLinkBasis μ hD hU T b ev o c)
    (hK : IsWeaklyCoupled (massiveCouplings Λ hT a β plaq m ε) T
      (fun _ ↦ basis n) (fun _ ↦ parity) (fun x ↦ massiveVacuum n (m x)) (fun _ s ↦ (-1) ^ s.card)
      (fun x s ↦ m x * s.card) a c Δ v k d) (m₁ : V → ℝ)
    (L : Submodule ℂ ((⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) (i : ℕ) :
    BddBelow (minMaxBoundsOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a m₁) L i) := by
  obtain ⟨c₀, hc₀⟩ := exists_mul_le_fermionicHamiltonian (Λ := Λ)
    (K := massiveCouplings Λ hT a β plaq m₁ ε) μ hb.haarInner_eq hb.casimir_eq (fun k ↦ by
      by_cases hk : k = o
      · rw [hk, hb.ev_vacuum]
      · exact hK.link_gap.pos.le.trans (hb.le_ev k hk)) (fun _ ↦ rfl)
    (fun e ↦ (pos_of_mul_pos_left (hK.isWeak.gap_pos.trans_le (hK.le_link e))
      hK.link_gap.pos.le).le) fun v ↦ isFermionSite_massiveMatter D (m₁ v)
  exact ⟨c₀, fun e he ↦ le_of_mem_minMaxBoundsOn (fun Φ _ ↦ hc₀ Φ) he⟩

/-- **A chemical potential shifts the lowest energy with `N₀` fermions by `-s N₀`.** -/
theorem minMaxValueOn_numberSector_sub {a : E → ℝ} (s : ℝ) {N₀ : ℕ}
    (hne : numberSector D Λ m N₀ ≠ ⊥)
    (hbdd : BddBelow (minMaxBoundsOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) (numberSector D Λ m N₀) 0)) :
    minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a m) (numberSector D Λ m N₀) 0 =
      minMaxValueOn (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) (numberSector D Λ m N₀) 0 +
          s * N₀ := by
  obtain ⟨Φ₀, hΦ₀, hΦ₀0⟩ := (Submodule.ne_bot_iff _).1 hne
  rw [← minMaxValueOn_smul_one_add (minMaxBoundsOn_nonempty
    ((Submodule.span_singleton_le_iff_mem _ _).2 hΦ₀) (finrank_span_singleton hΦ₀0)) hbdd]
  have h1 : ∀ Φ ∈ numberSector D Λ m N₀, (basisInner (productBasis (fun _ : V ↦ basis n)
      fun _ : E ↦ b) Φ (massiveHamiltonian hT β plaq ε a m Φ)).re =
        (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) Φ
          ((((s * N₀ : ℝ) : ℂ) • 1 + massiveHamiltonian hT β plaq ε a fun v ↦ m v - s) Φ)).re :=
    fun Φ hΦ ↦ by
      rw [LinearMap.add_apply, map_add, Complex.add_re, re_basisInner_massiveHamiltonian_sub s hΦ,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      ring
  refine congrArg sInf (Set.ext fun e ↦ exists_congr fun W ↦ and_congr_right fun hW ↦
    and_congr_right fun _ ↦ forall₂_congr fun Φ hΦ ↦ ?_)
  rw [h1 Φ (hW hΦ)]

end Sector

end YangMills

end LGT

end
