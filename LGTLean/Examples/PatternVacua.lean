/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterClustering
import LGTLean.Examples.PatternSymmetry
import LGTLean.Examples.SelectedVacuum
import LGTLean.Models.YangMills.MatterLatticeMeanEnergy
import LGTLean.Reduction.TwoVacua

/-!
# Two vacua of massless staggered quarks, in the transformed frame

Let `H₀` be the energy of the two patterns of massless staggered quarks at strong coupling
(`LGT.YangMills.MatterSites.patternEnergy`): the electric energy, split in two parts, and the
energies `J w_e` of the walls between vertices with equal occupation. On a connected lattice with
two colours it vanishes on exactly two configurations without flux, the vertices of one colour full
and those of the other empty (`LGT.YangMills.MatterSites.IsPatternEnergy.forall_eq_zero_iff`).

`LGT.YangMills.IsLinkBasis.exists_vacua_of_isBoundedFamily`: **`H₀ + ∑_X W_X` with small local
gauge-invariant even operators `W_X` that commute with a charge conjugation has two low
gauge-invariant states with a gap above them; the energy of every link is small in both, and the
density of fermions at one vertex tells two orthonormal combinations of them apart.** All bounds are
uniform in the lattice, except for the splitting, which decays exponentially with the number of the
vertices.

`LGT.YangMills.IsLinkBasis.exists_isConjugationOp`: the charge conjugation of the gauge theory is
such a symmetry.

**This is not yet a theorem on the Hamiltonian of the gauge theory.** That the Kogut–Susskind
Hamiltonian with massless quarks is unitarily equivalent to such an `H₀ + ∑_X W_X` is a hypothesis
here; see `docs/conjectures/massless_quarks_gap.md`.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

/-- A product of operators that multiply the basis vectors of a configuration by numbers. -/
theorem LocalCutoff.IsSiteProduct.extendL2_ketL2_of_eigen {𝔼 κ M : Type*} [Fintype 𝔼]
    [AddCommGroup M] [Module ℂ M] {B : Module.Basis κ ℂ M}
    {X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {A : 𝔼 → Module.End ℂ M} (h : IsSiteProduct B X A) {C : ℝ}
    (hX : IsL2Bounded (configBasisL2 𝔼 κ) X C) {y : 𝔼 → κ} {z : 𝔼 → ℂ}
    (hy : ∀ s, A s (B (y s)) = z s • B (y s)) :
    extendL2 (configBasisL2 𝔼 κ) X (ketL2 y) = (∏ s, z s) • ketL2 y := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [extendL2_ketL2_apply hX, h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
  simp only [hy, map_smul, Finsupp.smul_apply, B.repr_self, smul_eq_mul, Finset.prod_mul_distrib]
  congr 1
  split_ifs with hx
  · exact Finset.prod_eq_one fun s _ ↦ by rw [hx, Finsupp.single_eq_same]
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 hx
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Finsupp.single_eq_of_ne hs)

namespace YangMills

namespace MatterSites

open RepFunctions

/-! ### The physical states -/

section Physical

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}

local notation "𝐅" =>
  physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅

/-- **A function of the configuration that the gauge transformations preserve** maps the physical
states to physical states. -/
theorem mul_mem_physicalSubspace {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)} {f : (E ⊕ V → κ × Finset n) → ℂ}
    (hA : ∀ ψ x, A ψ x = f x * ψ x)
    (hf : ∀ g x y, gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g
      (ketL2 y) x ≠ 0 → f x = f y) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)} (hψ : ψ ∈ 𝐅) :
    A ψ ∈ 𝐅 := by
  refine ⟨fun g ↦ lp.ext (funext fun x ↦ ?_), fun x s hx ↦ by rw [hA, hψ.2 x s hx, mul_zero]⟩
  rw [apply_eq_mul_of_forall_ne_zero (hf g) (hA ψ), hψ.1 g, hA]

/-- **The patterns are gauge invariant** for matrices of determinant one: a full vertex has no
charge. -/
theorem ketL2_pattern_mem_physicalSubspace
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hdet : ∀ g, (D g).det = 1)
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) (c : V → Bool) :
    (ketL2 (pattern o c) : ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ 𝐅 := by
  have h1 : (MatterLattice.trialState b (FermionFock.basis n) o ∅
      (fun v ↦ FermionFock.basis n (fill n (c v))) :
      ConfigL2 (E ⊕ V) (κ × Finset n)) = ketL2 (pattern o c) := by
    refine lp.ext (funext fun x ↦ ?_)
    classical
    rw [MatterLattice.trialState, productState_apply, ketL2_apply]
    have h2 : ∀ s, (b.tensorProduct (FermionFock.basis n)).repr
        (MatterLattice.trialFactor b (FermionFock.basis n) o ∅
          (fun v ↦ FermionFock.basis n (fill n (c v))) s) (x s) =
        if x s = pattern o c s then 1 else 0 := fun s ↦ by
      have h3 : MatterLattice.trialFactor b (FermionFock.basis n) o ∅
          (fun v ↦ FermionFock.basis n (fill n (c v))) s =
          b.tensorProduct (FermionFock.basis n) (pattern o c s) := by
        rcases s with e | v <;> rw [Module.Basis.tensorProduct_apply] <;> rfl
      rw [h3, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [h2]
    split_ifs with hx
    · exact Finset.prod_eq_one fun s _ ↦ ite_eq_left (congrFun hx s)
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hx
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  rw [← h1]
  refine MatterLattice.trialState_mem_physicalSubspace hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary ho fun v g ↦ ?_
  change FermionFock.secondQ (D g) _ = _
  rw [fill]
  split_ifs
  · rw [FermionFock.secondQ_basis_univ, hdet, one_smul]
  · have h2 : FermionFock.basis n ∅ = 1 := FermionFock.basis_empty
    rw [h2, FermionFock.secondQ_apply_one]

/-- **A vertex without flux on its links is empty or full in a gauge-invariant state**, if the group
contains an element that acts as a primitive `N`-th root of unity. -/
theorem card_eq_of_mem_physicalSubspace_of_incident
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    {z : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz : D z = ζ • 1)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ 𝐅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) (v : V)
    (hflux : ∀ e, Λ.src e = v ∨ Λ.dst e = v → (x (.inl e)).1 = o) :
    (x (.inr v)).2.card = 0 ∨ (x (.inr v)).2.card = Fintype.card n := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  let g : V → G := Pi.mulSingle v z
  have h1 : gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g (ketL2 x) =
      (∏ s, Sum.elim (fun _ : E ↦ 1)
        (fun w : V ↦ if w = v then ζ ^ (x (.inr v)).2.card else 1) s : ℂ) • ketL2 x := by
    refine (isSiteProduct_gauge g).extendL2_ketL2_of_eigen (isL2Bounded_gauge hl hr hM g) fun s ↦ ?_
    rcases s with e | w
    · obtain ⟨c, hc⟩ := ho
      rw [Module.Basis.tensorProduct_apply]
      change (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b (x (.inl e)).1) ⊗ₜ[ℂ] _ =
        (1 : ℂ) • _
      rw [one_smul]
      by_cases he : Λ.src e = v ∨ Λ.dst e = v
      · rw [hflux e he, hc]
        congr 1
      · rw [not_or] at he
        rw [show g (Λ.src e) = 1 from Pi.mulSingle_eq_of_ne he.1 _,
          show g (Λ.dst e) = 1 from Pi.mulSingle_eq_of_ne he.2 _, map_one, map_one, one_mul,
          one_apply_eq_self]
        rfl
    · rw [Module.Basis.tensorProduct_apply]
      change b _ ⊗ₜ[ℂ] FermionFock.secondQ (D (g w)) (FermionFock.basis n (x (.inr w)).2) = _
      change _ = (if w = v then ζ ^ (x (.inr v)).2.card else 1 : ℂ) • _
      by_cases hw : w = v
      · subst hw
        rw [ite_eq_left rfl, show g w = z from Pi.mulSingle_eq_same _ _, hz,
          FermionFock.secondQ_smul_one_basis, TensorProduct.tmul_smul]
      · rw [ite_eq_right hw, one_smul, show g w = 1 from Pi.mulSingle_eq_of_ne hw _, map_one]
        have h2 : FermionFock.secondQ (1 : Matrix n n ℂ) (FermionFock.basis n (x (.inr w)).2) =
            FermionFock.basis n (x (.inr w)).2 := by
          have h3 := FermionFock.secondQ_smul_one_basis (1 : ℂ) (x (.inr w)).2
          rwa [one_smul, one_pow, one_smul] at h3
        rw [h2]
  rw [Fintype.prod_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true] at h1
  -- the matrix element with the state
  have h2 : ψ x = starRingEnd ℂ (ζ ^ (x (.inr v)).2.card) * ψ x := by
    have h3 : ⟪gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g (ketL2 x),
        ψ⟫_ℂ = ψ x := by
      have h4 := adjoint_gaugeL2 (Λ := Λ) hl hr hM g⁻¹
      rw [inv_inv] at h4
      rw [← h4, ContinuousLinearMap.adjoint_inner_left, hψ.1, inner_ketL2]
    rw [h1, inner_smul_left, inner_ketL2] at h3
    exact h3.symm
  have h3 : ζ ^ (x (.inr v)).2.card = 1 := by
    have h4 := mul_right_cancel₀ hx ((one_mul _).trans h2)
    have h5 := congrArg (starRingEnd ℂ) h4
    rwa [map_one, Complex.conj_conj, eq_comm] at h5
  obtain ⟨m, hm⟩ := hζ.dvd_of_pow_eq_one _ h3
  have h4 := (x (.inr v)).2.card_le_univ
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact .inl (by simpa using hm)
  · exact .inr (le_antisymm h4 (hm ▸ Nat.le_mul_of_pos_right _ hm0))

/-- **Without flux every vertex is empty or full in a gauge-invariant state**, if the group contains
an element that acts as a primitive `N`-th root of unity. -/
theorem card_eq_of_mem_physicalSubspace
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (ho : ∃ r, b o = algebraMap ℂ (Space D) r)
    {z : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz : D z = ζ • 1)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ 𝐅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) (hflux : ∀ e, (x (.inl e)).1 = o) (v : V) :
    (x (.inr v)).2.card = 0 ∨ (x (.inr v)).2.card = Fintype.card n :=
  card_eq_of_mem_physicalSubspace_of_incident hl hr hU ho hζ hz hψ hx v fun e _ ↦ hflux e

end Physical

/-! ### The patterns are the configurations without energy -/

section Patterns

variable {n : Type*} [Fintype n] [Nonempty n] {κ V E : Type*} {Λ : Lattice V E} {o : κ}
  {u : Bool → E → κ → ℝ} {J Ji Je : ℝ} {c : V → Bool}

/-- Every vertex of a connected lattice with at least two vertices is the end of a link. -/
theorem exists_link_of_connected [Nontrivial V]
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) (v : V) :
    ∃ e, v = Λ.src e ∨ v = Λ.dst e := by
  by_contra! h
  obtain ⟨w, hw⟩ := exists_ne v
  rcases hconn {v} fun e ↦ by simp [Ne.symm (h e).1, Ne.symm (h e).2] with h1 | h1
  · exact hw (h1 w)
  · exact h1 v rfl

/-- **The configurations without energy are the two patterns.** -/
theorem IsPatternEnergy.forall_eq_zero_iff [Nontrivial V] (hE : IsPatternEnergy n o u J Ji Je)
    (hc : ∀ e, c (Λ.dst e) = !c (Λ.src e))
    (hconn : ∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A)
    (x : E ⊕ V → κ × Finset n) : (∀ b, patternEnergy Λ o u J Ji b x = 0) ↔
      ∃ f : Bool, pattern o (fun v ↦ c v ^^ f) = x := by
  classical
  constructor
  · intro h
    have hidle : ∀ s, idleValue o ∅ s x = 1 := fun s ↦ by
      by_contra h0
      have h1 : (if idleValue o ∅ s x = 1 then 0 else Ji) = 0 := h (.inr s)
      rw [ite_eq_right h0] at h1
      linarith [hE.div_pos, hE.div_le_idle]
    have hlink := fun e ↦ hE.of_eq_zero (h (.inl (e, false)))
    let g : V → Bool := fun v ↦ decide ((x (.inr v)).2 = Finset.univ)
    have hfill : ∀ (v : V) (f : Bool), (x (.inr v)).2 = fill n f → g v = f := fun v f hf ↦ by
      have h1 : (x (.inr v)).2 = Finset.univ ↔ f = true := by
        rw [hf, ← fill_inj (n := n) (f := f) (f' := true)]
        rfl
      simp only [g, h1]
      cases f <;> rfl
    have hg : ∀ v, (x (.inr v)).2 = fill n (g v) := fun v ↦ by
      obtain ⟨e, he⟩ := exists_link_of_connected hconn v
      obtain ⟨-, f, h1, h2⟩ := hlink e
      rcases he with rfl | rfl
      · rw [hfill _ _ h1, h1]
      · rw [hfill _ _ h2, h2]
    have hg' : ∀ e, g (Λ.dst e) = !g (Λ.src e) := fun e ↦ by
      obtain ⟨-, f, h1, h2⟩ := hlink e
      rw [hfill _ _ h1, hfill _ _ h2]
    have hx : ∀ f : Bool, (∀ v, g v = (c v ^^ f)) → pattern o (fun v ↦ c v ^^ f) = x := by
      refine fun f hf ↦ funext fun s ↦ ?_
      rcases s with e | v
      · exact (Prod.ext (hlink e).1 (idleValue_inl_eq_one.1 (hidle (.inl e)))).symm
      · refine (Prod.ext (idleValue_inr_eq_one.1 (hidle (.inr v))) ?_).symm
        rw [hg, hf]
        rfl
    rcases hconn {v | g v = c v} (fun e ↦ by
      simp only [Set.mem_ofPred_eq, hg', hc]
      cases g (Λ.src e) <;> cases c (Λ.src e) <;> simp) with h1 | h1
    · exact ⟨false, hx false fun v ↦ by rw [Bool.xor_false]; exact h1 v⟩
    · refine ⟨true, hx true fun v ↦ ?_⟩
      have h2 : g v ≠ c v := h1 v
      revert h2
      cases g v <;> cases c v <;> simp
  · rintro ⟨f, rfl⟩ b
    exact hE.pattern_eq_zero (fun e ↦ by
      rw [hc, Bool.not_xor]) b

/-- `f - f²` for the density `f = k/N` at one end of a link is at most the energy of the wall. -/
theorem div_sub_sq_le_wallEnergy {N k l : ℕ} (hN : 0 < N) (hk : k ≤ N) (hl : l ≤ N) :
    (k / N : ℝ) - (k / N : ℝ) ^ 2 ≤ wallEnergy N k l := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (k / N : ℝ) ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hk)
  have h2 : (l / N : ℝ) ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hl)
  have h3 : (0 : ℝ) ≤ k / N := by positivity
  have h4 : (0 : ℝ) ≤ l / N := by positivity
  have h5 : wallEnergy N k l = 1 - ((k / N : ℝ) * (1 - l / N) + (l / N : ℝ) * (1 - k / N)) := by
    rw [wallEnergy]
    field_simp
  rw [h5]
  nlinarith [mul_nonneg h4 (mul_nonneg h3 h3), mul_nonneg h4 (sq_nonneg (1 - (k / N : ℝ))),
    mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (1 - (k / N : ℝ))),
    mul_nonneg h4 (sq_nonneg (k / N : ℝ))]

end Patterns

/-- At most `3 |X|` of the energies are inside a set `X` of sites. -/
theorem card_patternSupport_le {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] {Λ : Lattice V E} (X : Finset (E ⊕ V)) :
    ((Finset.univ.filter fun b ↦ patternSupport Λ b ⊆ X).card : ℝ) ≤ 3 * X.card := by
  have h1 : (Finset.univ.filter fun b ↦ patternSupport Λ b ⊆ X).card ≤
      (X ×ˢ (Finset.univ : Finset (Option Bool))).card := by
    refine Finset.card_le_card_of_injOn
      (Sum.elim (fun p : E × Bool ↦ (.inl p.1, some p.2)) fun s ↦ (s, none)) (fun b hb ↦ ?_) ?_
    · have hb' : patternSupport Λ b ⊆ X := (Finset.mem_filter.1 hb).2
      refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
      rcases b with ⟨e, f⟩ | s
      · exact hb' (inl_mem_hopSites.2 rfl)
      · exact hb' (Finset.mem_singleton_self s)
    · rintro (⟨e, f⟩ | s) _ (⟨e', f'⟩ | s') _ h <;> simp_all
  rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_bool] at h1
  rw [mul_comm]
  exact_mod_cast h1

/-- A function of the states of the sites in `X₀` commutes with the local operators on the other
sites. -/
theorem commute_of_diagonal {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {n : Type*} [Fintype n] {B : Type*} {h : B → (E ⊕ V → κ × Finset n) → ℝ}
    {I : B → Finset (E ⊕ V)} {𝒮 : Set (Finset (E ⊕ V))}
    {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {q : V → Finset n → ℂ} (r : V ↪ ℕ) {X₀ : Finset (E ⊕ V)} {f : (E ⊕ V → κ × Finset n) → ℂ}
    {A O : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = f x * ψ x)
    (hf : ∀ x y : E ⊕ V → κ × Finset n, (∀ s ∈ X₀, x s = y s) → f x = f y)
    {X : Finset (E ⊕ V)} (hX : Disjoint X₀ X)
    (hO : letI := rankOrder r
      O ∈ symmetricSpace h I (vertexParity (E := E) (κ := κ) q ∅) vertexRel 𝒮 𝒲 X) :
    Commute A O := by
  classical
  let _ := rankOrder r
  have h1 : A ∈ symmetricSpace h I (vertexParity (E := E) (κ := κ) q ∅) vertexRel
      Set.univ ∅ X₀ :=
    diagonal_mem_symmetricSpace (Set.mem_univ _) hA hf (fun U hU' ↦ hU'.elim)
  have h2 := ((mem_symmetricSpace (Set.mem_univ _)).1 h1).1
  by_cases hX' : X ∈ 𝒮
  · exact (fermionNet (isOddOrder_vertexParity q ∅)).commute_of_disjoint
      hX h2 ((mem_symmetricSpace hX').1 hO).1
  · rw [eq_zero_of_mem_symmetricSpace hX' hO]
    exact Commute.zero_right _

/-- The density at a vertex commutes with the local operators on the other sites. -/
theorem commute_density {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {n : Type*} [Fintype n] {B : Type*} {h : B → (E ⊕ V → κ × Finset n) → ℝ}
    {I : B → Finset (E ⊕ V)} {𝒮 : Set (Finset (E ⊕ V))}
    {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {q : V → Finset n → ℂ} (r : V ↪ ℕ) {v₀ : V}
    {A O : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = (((x (.inr v₀)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x)
    {X : Finset (E ⊕ V)} (hX : .inr v₀ ∉ X)
    (hO : letI := rankOrder r
      O ∈ symmetricSpace h I (vertexParity (E := E) (κ := κ) q ∅) vertexRel 𝒮 𝒲 X) :
    Commute A O :=
  commute_of_diagonal r (X₀ := {.inr v₀}) hA
    (fun x y hxy ↦ by rw [hxy _ (Finset.mem_singleton_self _)])
    (Finset.disjoint_singleton_left.2 hX) hO

/-- The identity is in the space of the sites of a link. -/
theorem one_mem_symmetricSpace_hopSites {κ V E : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] {n : Type*} [Fintype n] {Λ : Lattice V E} {B : Type*}
    {h : B → (E ⊕ V → κ × Finset n) → ℝ} {I : B → Finset (E ⊕ V)}
    {𝒲 : Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
    {p : E ⊕ V → κ × Finset n → ZMod 2} {rel : E ⊕ V → E ⊕ V → Prop} [DecidableRel rel] (e : E) :
    1 ∈ symmetricSpace h I p rel (linkSupports Λ) 𝒲 (hopSites Λ e) := by
  have h1 : hopSites Λ e ∈ linkSupports Λ := by
    refine ⟨{e}, ⟨Finset.singleton_nonempty e, fun A _ ↦ ?_⟩, by simp⟩
    by_cases h2 : Λ.src e ∈ A
    · exact .inl (by simpa using h2)
    · exact .inr (by simpa using h2)
  exact diagonal_mem_symmetricSpace (g := 1) h1 (fun ψ x ↦ (one_mul _).symm)
    (fun _ _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl

end MatterSites

open MatterSites RepFunctions

/-- The density of fermions at a vertex is at most one. -/
theorem norm_le_one_of_density {n : Type*} [Fintype n] {κ V E : Type*} {v : V}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) : ‖A‖ ≤ 1 := by
  refine A.opNorm_le_bound zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun x ↦ ?_
  rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast (x (.inr v)).2.card_le_univ) (by positivity))

/-- The density of fermions at a vertex is self-adjoint. -/
theorem isSelfAdjoint_of_density {n : Type*} [Fintype n] {κ V E : Type*} {v : V}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) :
    IsSelfAdjoint A := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ χ
  change ⟪A ψ, χ⟫_ℂ = ⟪ψ, A χ⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [hA, hA]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The two patterns of a two-colouring are different. -/
theorem pattern_xor_injective {n : Type*} [Fintype n] [Nonempty n] {κ V E : Type*} [Nonempty V]
    (o : κ) (c : V → Bool) :
    Function.Injective fun f ↦ (pattern o fun v ↦ c v ^^ f : E ⊕ V → κ × Finset n) := by
  intro f f' hff
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have h1 := (fill_inj (n := n)).1 (congrArg Prod.snd (congrFun hff (.inr v)))
  revert h1
  cases c v <;> cases f <;> cases f' <;> simp

/-- **The density of fermions in the two patterns** of a two-colouring `c`: the pattern `i` is full
at the vertices with `c v ≠ i`, and the matrix elements between the two patterns vanish. -/
theorem inner_pattern_density {n : Type*} [Fintype n] [Nonempty n] {κ V E : Type*} {o : κ}
    {c : V → Bool} {v : V}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ ψ x, A ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) (i j : Bool) :
    ⟪ketL2 (pattern o fun v ↦ c v ^^ i), A (ketL2 (pattern o fun v ↦ c v ^^ j))⟫_ℂ =
      if i = j ∧ (c v ^^ i) = true then 1 else 0 := by
  rw [inner_ketL2, hA, ketL2_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_one]
    change (((fill n (c v ^^ i)).card / Fintype.card n : ℝ) : ℂ) = _
    cases h : (c v ^^ i) <;> simp [fill]
  · have : Nonempty V := ⟨v⟩
    rw [ite_eq_right fun h ↦ hij (pattern_xor_injective o c h), mul_zero,
      ite_eq_right fun h ↦ hij h.1]

/-- **Two vacua above the patterns of massless staggered quarks.** Let `D` be a continuous unitary
matrix representation of a compact group with matrices of determinant one, such as that of `SU(N)`.
For every `κ₀ > 0` there are `a₀ > 0` and `C ≥ 0` with `C a₀ ≤ 1` and the following property. Let
the lattice be finite, connected and with two colours, and let

* `H₀ = ∑_b h_b` be `LGT.YangMills.MatterSites.patternEnergy`, where the two parts of the electric
  energy commute with the translations of the group and bound a multiple of the Casimir operator;
* `Q` be a charge conjugation that preserves the gauge-invariant states;
* `W_X` be self-adjoint even local operators that commute with `Q`, with the gauge transformations
  and with the signs of the idle factors, with bounds `w_X` relative to the energy in units of
  `J/N`, and `∑_{X ∋ s} e^{κ₀ |X|} w_X ≤ a ≤ a₀` for every site `s`;
* `Δ₀` be a lower bound of `H₀` on the configurations other than the two patterns that occur in
  gauge-invariant states, and `2 η < (1 - C a) Δ₀` for `η = 3 (J/N) (|E| + |V|) e^{-κ₀ |V| / 2}`.

Then `H = H₀ + ∑_X W_X` has on the gauge-invariant states two orthonormal low eigenvectors with
energies in `[E₀, E₀ + 2 η]` and the gap `(1 - C a) Δ₀` above `E₀`. In every normalized state of
their span the mean of every `h_b` is at most `ρ J/N`, where `ρ = e^{3 κ₀} (C a + 6 η N / J)`.

The span has an orthonormal basis `φ_i`, `i ∈ {0, 1}`, in which for every vertex `v` the matrix of
the density `n_v / N` differs by at most `C a + 8 η / ((1 - C a) Δ₀)` from that in the two patterns:
one basis for all vertices.

Let `A = n_v / N` be the density of fermions at a vertex, and let `A'` be self-adjoint,
`‖A' - A‖ ≤ ε`, and `A' Q = Q (1 - A')`. Then the span has an orthonormal basis in which the form of
`A'` is diagonal; its two values add up to one, and the square of their distance is at least
`1 - 4 ((2 (J/N) (1 + 3 ρ / κ₀) a + 2 η) / ((1 - C a) Δ₀) + ρ + 3 ε)`. -/
theorem IsLinkBasis.exists_vacua_of_isBoundedFamily {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hdet : ∀ g, (D g).det = 1) {κ₀ : ℝ} (hκ : 0 < κ₀) :
    ∃ a₀ C : ℝ, 0 < a₀ ∧ 0 ≤ C ∧ C * a₀ ≤ 1 ∧ ∀ {V E : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Nontrivial V] {Λ : Lattice V E} {c : V → Bool}
      {u : Bool → E → κ → ℝ} {J Ji Je α Δ₀ η a : ℝ}
      {Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
      {W : Finset (E ⊕ V) →
        ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
      {w : Finset (E ⊕ V) → ℝ} (q : V → Finset n → ℂ) (r : V ↪ ℕ),
      IsPatternEnergy n o u J Ji Je → (∀ e, c (Λ.dst e) = !c (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      0 < α → (∀ e k, α * ev k ≤ u false e k + u true e k) → IsConjugationOp o u Q →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        Q ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) →
      (letI := rankOrder r;
        IsBoundedFamily (patternEnergy Λ o u J Ji) (patternSupport Λ) (J / Fintype.card n)
          (symmetricSpace (patternEnergy Λ o u J Ji) (patternSupport Λ)
            (vertexParity (E := E) (κ := κ) q ∅) vertexRel (linkSupports Λ)
            (energySymmetries b Λ o Q)) W w) →
      (∀ X, IsSelfAdjoint (W X)) → HasWeight κ₀ w a → 0 ≤ a → a ≤ a₀ → 0 ≤ Δ₀ →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        ∀ x, ψ x ≠ 0 → (∃ b, patternEnergy Λ o u J Ji b x ≠ 0) →
          Δ₀ ≤ ∑ b, patternEnergy Λ o u J Ji b x) →
      η = 3 * (J / Fintype.card n) * Fintype.card (E ⊕ V) *
        Real.exp (-(κ₀ / 2 * Fintype.card V)) →
      2 * η < (1 - C * a) * Δ₀ →
      ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : Bool → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ b, patternEnergy Λ o u J Ji b x) (∑ X, W X) Ψ En E₀ (2 * η)
          ((1 - C * a) * Δ₀) ∧
        (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 → ∀ b,
          Summable (fun x ↦ patternEnergy Λ o u J Ji b x * ‖φ x‖ ^ 2) ∧
          ∑' x, patternEnergy Λ o u J Ji b x * ‖φ x‖ ^ 2 ≤
            Real.exp (κ₀ * 3) * (C * a + 6 * η / (J / Fintype.card n)) * (J / Fintype.card n)) ∧
        (∃ φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n), Orthonormal ℂ φ ∧
          (∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) ∧
          ∀ (v : V) {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
            (∀ ψ x, A ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) → ∀ i j,
              ‖⟪φ i, A (φ j)⟫_ℂ - if i = j ∧ (c v ^^ i) = true then 1 else 0‖ ≤
                C * a + 8 * η / ((1 - C * a) * Δ₀)) ∧
        ∀ (v₀ : V) {A A' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
            ConfigL2 (E ⊕ V) (κ × Finset n)} {ε : ℝ},
          (∀ ψ x, A ψ x = (((x (.inr v₀)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) →
          IsSelfAdjoint A' → ‖A' - A‖ ≤ ε → A' * Q = Q * (1 - A') →
          ∃ (φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (m : Bool → ℝ), Orthonormal ℂ φ ∧
            Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
            (∀ i j, ⟪φ i, A' (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
            ∀ i j, i ≠ j → m i + m j = 1 ∧ 1 - 4 * ((2 * (J / Fintype.card n) *
              (1 + Real.exp (κ₀ * 3) * (C * a + 6 * η / (J / Fintype.card n)) * 3 / κ₀) * a +
                2 * η) / ((1 - C * a) * Δ₀) +
              Real.exp (κ₀ * 3) * (C * a + 6 * η / (J / Fintype.card n)) + 3 * ε) ≤
                |m i - m j| ^ 2 := by
  obtain ⟨a₀, C, ha₀, hC, hCa, H⟩ := exists_isGappedGroundSpaceOn_energy_le hκ
  refine ⟨a₀, C, ha₀, hC, hCa, ?_⟩
  intro V E _ _ _ _ _ Λ c u J Ji Je α Δ₀ η a Q W w q r hE hc hconn hu hα hαu hQ hQF hW hWs hw ha0 ha
    hΔ₀ hΔ hη hηΔ
  classical
  let _ := rankOrder r
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc₀.trans (hb.le_ev k hk)
  set F := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
    with hF
  set h := patternEnergy (n := n) Λ o u J Ji with hh
  have hJ : 0 < J / Fintype.card n := hE.div_pos
  have hpos : ∀ b x, 0 ≤ h b x := hE.nonneg
  have h𝒲 := isEnergySymmetry_of_mem (Λ := Λ) hl hr hU hu hQ
  have h𝒞 := hQ.isPatternSpace hE h𝒲 (Set.mem_insert _ _) hc hconn q r
  set 𝒞 := symmetricSpace h (patternSupport Λ) (vertexParity (E := E) (κ := κ) q ∅) vertexRel
    (linkSupports Λ) (energySymmetries b Λ o Q) with h𝒞def
  have h𝒞W : ∀ X, ∀ A ∈ 𝒞 X, ∀ U ∈ energySymmetries b Λ o Q, Commute U A := fun X A hA U hU' ↦ by
    by_cases hX : X ∈ linkSupports Λ
    · exact ((mem_symmetricSpace hX).1 hA).2.2 U hU'
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact Commute.zero_right _
  have hgauge : ∀ g x y, MatterSites.gaugeL2 b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) g (ketL2 y) x ≠ 0 → ∀ b, h b x = h b y := fun g x y hxy b ↦
    (isEnergySymmetry_gaugeL2 hl hr hU hu g).patternEnergy_eq b hxy
  have hidle : ∀ ψ ∈ F, ∀ x s, idleValue o ∅ s x ≠ 1 → ψ x = 0 := fun ψ hψ ↦ hψ.2
  -- the finite sets
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ F, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ F := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hM hT hb.casimir_eq M hψ
  -- a function that tends to infinity
  let d' : (E ⊕ V → κ × Finset n) → ℝ := fun x ↦ ∑ b, h b x + ∑ v, ev (x (.inr v)).1
  have hd' : Tendsto d' cofinite atTop := by
    refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_idleEnergy (E := E) (V := V) (m := Finset n)
      (a := fun _ ↦ α) (M := fun _ _ ↦ 0) (M₁ := 0) hα (fun _ ↦ le_rfl) (by simp) hev hb.finite)
    refine add_le_add_left ?_ _
    have h1 : ∑ b, h b x = ∑ p : E × Bool, h (.inl p) x + ∑ s, h (.inr s) x :=
      Fintype.sum_sum_type _
    have h2 : ∑ p : E × Bool, h (.inl p) x =
        ∑ e, (h (.inl (e, true)) x + h (.inl (e, false)) x) := by
      rw [Fintype.sum_prod_type]
      simp
    have h3 : 0 ≤ ∑ s, h (.inr s) x := Finset.sum_nonneg fun s _ ↦ hpos _ x
    have h4 : ∑ e, α * ev (x (.inl e)).1 ≤ ∑ e, (h (.inl (e, true)) x + h (.inl (e, false)) x) := by
      refine Finset.sum_le_sum fun e _ ↦ (hαu e _).trans ?_
      change _ ≤ u true e _ + (u false e _ + J * wallEnergy _ _ _)
      have h5 := mul_nonneg hE.pos.le (wallEnergy_nonneg
        (x (.inr (Λ.src e))).2.card_le_univ (x (.inr (Λ.dst e))).2.card_le_univ)
      linarith
    rw [MatterLattice.latticeEnergy, h1, h2]
    simp only [Finset.sum_const_zero, add_zero]
    linarith
  have hphase : ∀ s, ∀ ψ ∈ F, phase (fun x ↦ ∑ b, h b x) s ψ ∈ F := by
    refine fun s ψ hψ ↦ mul_mem_physicalSubspace (phase_apply _ s) (fun g x y hxy ↦ ?_) hψ
    rw [Finset.sum_congr rfl fun b _ ↦ hgauge g x y hxy b]
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o}, d' x = ∑ b, h b x := by
    intro x hx
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    change _ + _ = _
    rw [h1, add_zero]
  have hgap : ∀ χ ∈ F, (∀ f : Bool, χ (pattern o fun v ↦ c v ^^ f) = 0) →
      Summable (fun x ↦ (∑ b, h b x) * ‖χ x‖ ^ 2) →
      Δ₀ * ‖χ‖ ^ 2 ≤ ∑' x, (∑ b, h b x) * ‖χ x‖ ^ 2 := by
    intro χ hχF hχ hsum
    rw [← tsum_norm_sq, ← tsum_mul_left]
    refine ((FluxTail.summable_norm_sq χ).mul_left Δ₀).tsum_le_tsum (fun x ↦ ?_) hsum
    by_cases hx : ∃ b, h b x ≠ 0
    · by_cases h0 : χ x = 0
      · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hΔ χ hχF x h0 hx) (sq_nonneg _)
    · push Not at hx
      obtain ⟨f, rfl⟩ := (hE.forall_eq_zero_iff hc hconn x).1 hx
      rw [hχ f]; simp
  have hcov : ∀ b, (∃ X : Finset (E ⊕ V), X.Nonempty ∧ 1 ∈ 𝒞 X ∧ patternSupport Λ b ⊆ X ∧
      X.card ≤ 3) ∨ ∀ ψ ∈ F, ∀ x, h b x * ‖ψ x‖ ^ 2 = 0 := by
    intro b
    rcases b with ⟨e, f⟩ | s
    · exact .inl ⟨hopSites Λ e, ⟨.inl e, inl_mem_hopSites.2 rfl⟩, one_mem_symmetricSpace_hopSites e,
        subset_rfl, Finset.card_le_three⟩
    · refine .inr fun ψ hψ x ↦ ?_
      by_cases hs : idleValue o ∅ s x = 1
      · rw [show h (.inr s) x = 0 from ite_eq_left hs, zero_mul]
      · rw [hidle ψ hψ x s hs, norm_zero, zero_pow two_ne_zero, mul_zero]
  obtain ⟨Ψ, En, E₀, φ, hΨ, hlocal, hφ, hφs, hbasis⟩ := H (ι := Bool)
    (p := fun f ↦ pattern o fun v ↦ c v ^^ f) (F := F) (d' := d')
    (S := {x | ∀ v, (x (.inr v)).1 = o})
    (D := MatterLattice.energyBox E V (Finset n) ev) (s := 3) hJ Fintype.card_pos hE.eq_zero_or_le
    patternSupport_nonempty h𝒞 hW hWs hw ha0 ha
    (pattern_xor_injective o c)
    (hE.forall_eq_zero_iff hc hconn) isClosed_physicalSubspace
    (fun f ↦ ketL2_pattern_mem_physicalSubspace hl hr hU hdet hb.vacuum _)
    (fun X A hA ψ hψ ↦ apply_mem_physicalSubspace hl hr hU (h𝒞W X A hA) hψ)
    hphase hd' hdd (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ hψ hx) hfin
    MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hbox
    hΔ₀ hgap hη hηΔ hcov
  refine ⟨Ψ, En, E₀, hΨ, hlocal, ⟨φ, hφ, hφs, fun v A hA i j ↦ ?_⟩, ?_⟩
  · have h1 := hbasis {.inr v} A (fun X hX O hO ↦
      (commute_density r hA (fun h0 ↦ hX ⟨_, Finset.mem_inter.2
        ⟨h0, Finset.mem_singleton_self _⟩⟩) hO).symm) i j
    have h2 : ‖A‖ ≤ 1 := norm_le_one_of_density hA
    rw [Finset.card_singleton, Nat.cast_one, mul_one, inner_pattern_density hA] at h1
    have h3 : 0 ≤ C * a + 8 * η / ((1 - C * a) * Δ₀) := by
      have h4 : 0 ≤ η := by rw [hη]; positivity
      have h5 : 0 < (1 - C * a) * Δ₀ := by linarith
      positivity
    exact h1.trans (mul_le_of_le_one_right h3 h2)
  intro v₀ A A' ε hA hA's hε hA'Q
  obtain ⟨e, he⟩ := exists_link_of_connected hconn v₀
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  refine exists_separated_values_of_isBoundedFamily hJ hpos hκ hW hWs hw (by simp) hΨ
    (by positivity) hηΔ hfin MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev) hbox (by positivity) hlocal zero_le_three
    card_patternSupport_le (Unitary.mem_iff.1 hQ.mem_unitary).1 hQF
    (fun X ↦ h𝒞W X _ (hW.mem X) _ (Set.mem_insert _ _))
    (fun b x y hxy ↦ hQ.patternEnergy_eq b hxy) (.inr v₀)
    (f := fun x ↦ (x (.inr v₀)).2.card / Fintype.card n) (b₀ := .inl (e, false)) hA
    (fun x ↦ by positivity)
    (fun x ↦ (div_le_one hN).2 (by exact_mod_cast (x (.inr v₀)).2.card_le_univ))
    (fun ψ hψ ↦ mul_mem_physicalSubspace hA (fun g x y hxy ↦ ?_) hψ) (fun X hX ↦ ?_)
    (fun x ↦ ?_) hA's hε hA'Q
  · rw [card_eq_of_gaugeL2_ne_zero hl hr hU g hxy v₀]
  · exact commute_density r hA hX (hW.mem X)
  · have hk := (x (.inr (Λ.src e))).2.card_le_univ
    have hk' := (x (.inr (Λ.dst e))).2.card_le_univ
    have h1 : ((x (.inr v₀)).2.card / Fintype.card n : ℝ) -
        ((x (.inr v₀)).2.card / Fintype.card n : ℝ) ^ 2 ≤
        wallEnergy (Fintype.card n) (x (.inr (Λ.src e))).2.card (x (.inr (Λ.dst e))).2.card := by
      rcases he with rfl | rfl
      · exact div_sub_sq_le_wallEnergy Fintype.card_pos hk hk'
      · rw [wallEnergy_comm]
        exact div_sub_sq_le_wallEnergy Fintype.card_pos hk' hk
    have h2 := wallEnergy_nonneg hk hk'
    have h3 : 0 ≤ u false e (x (.inl e)).1 := by
      by_cases h4 : (x (.inl e)).1 = o
      · rw [h4, hE.vacuum]
      · exact hJ.le.trans (hE.div_le_electric.trans (hE.le_electric _ e _ h4))
    have h4 : J / Fintype.card n ≤ J := div_le_self hE.pos.le (by exact_mod_cast Fintype.card_pos)
    change _ ≤ u false e _ + J * wallEnergy _ _ _
    exact ((mul_le_mul_of_nonneg_left h1 hJ.le).trans (mul_le_mul_of_nonneg_right h4 h2)).trans
      (le_add_of_nonneg_left h3)

/-- **The charge conjugation as a symmetry of the energies of the two patterns.** Let the electric
energies `u f e` commute with `f ↦ f ∘ θ`. The charge conjugation of
`LGT.YangMills.IsLinkBasis.exists_chargeConjugation` preserves the energies of the patterns and the
gauge-invariant states, if the matrices have determinant one, and it commutes with the plaquette
terms for real `β_p` and with the hopping terms for real `t_e` on the links whose ends have opposite
signs `η`. -/
theorem IsLinkBasis.exists_isConjugationOp {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ V E P ι : Type*} [DecidableEq V]
    [DecidableEq E] [Fintype V] [Fintype E] [Fintype ι] [DecidableEq ι] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hL : IsUnitaryLink b f (linkU D) (linkUrev D)) (hdet : ∀ g, (D g).det = 1) (Λ : Lattice V E)
    (r : V ↪ ℕ) (plaq : P → Σ x : V, Λ.Path x x) {β : P → ℂ} {t : E → ℂ}
    (hβ : ∀ p, star (β p) = β p) (ht : ∀ e, star (t e) = t e) {θ : G →* G} (h : IsDualHom D θ)
    (hθ : Continuous θ) (hs : Function.Surjective θ) {η : V → ℂ} (hη : ∀ v, η v * η v = 1)
    {u : Bool → E → κ → ℝ}
    (hu : ∀ f e, Commute (dualLink h) (diagonalEnd b fun k ↦ (u f e k : ℂ))) :
    ∃ Q : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
      IsConjugationOp o u Q ∧
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        Q ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) ∧
      (∀ p, Commute Q (fermionCoupling b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) r plaq β t (.inl p))) ∧
      ∀ e, Λ.src e ≠ Λ.dst e → η (Λ.src e) * η (Λ.dst e) = -1 →
        Commute Q (fermionCoupling b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) r plaq β t (.inr e)) := by
  obtain ⟨Q, h1, h2, h3, h4, -, -, h5, h6⟩ :=
    hb.exists_chargeConjugation hT hL Λ r plaq hβ ht h hθ hs hη
  refine ⟨Q, ⟨⟨Unitary.mem_iff.2 ⟨h1, h2⟩, fun x y hxy f e ↦ (h6 x y hxy).2.2.1 _ (hu f e) e,
    fun x y hxy ↦ .inr (h6 x y hxy).2.1, fun x y hxy s ↦ (h6 x y hxy).2.2.2 o ∅ s⟩,
    fun x y hxy ↦ (h6 x y hxy).2.1⟩, fun ψ hψ ↦ ⟨fun g ↦ ?_, fun x s hx ↦ ?_⟩, h3, h4⟩
  · have h7 := DFunLike.congr_fun (h5 g fun v ↦ hdet _) ψ
    change Q (MatterSites.gaugeL2 b (FermionFock.basis n) Λ _ (fun v ↦ θ (g v)) ψ) =
      MatterSites.gaugeL2 b (FermionFock.basis n) Λ _ g (Q ψ) at h7
    rw [← h7, hψ.1]
  · -- `ψ` is an eigenvector of the sign of the idle factor
    have h7 := apply_eq_mul_of_forall_ne_zero (U := Q) (f := idleValue o ∅ s) (g := idleValue o ∅ s)
      (fun x y hxy ↦ (h6 x y hxy).2.2.2 o ∅ s) (ψ := ψ) (φ := ψ) (fun y ↦ by
        by_cases hy : idleValue o ∅ s y = 1
        · rw [hy, one_mul]
        · rw [hψ.2 y s hy, mul_zero]) x
    by_contra h0
    exact hx (mul_right_cancel₀ h0 (h7.symm.trans (one_mul _).symm))

end YangMills

end LGT

end
