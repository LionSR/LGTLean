/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessThermal
import LGTLean.Models.YangMills.ReflectedGauge
import LGTLean.Realization.MirrorOccupation
import LGTLean.Reduction.ThermalCutoffLimit
import LGTLean.Reduction.ThermalNetworkCutoff

/-!
# Reflection positivity of the Gibbs state of a lattice gauge theory with fermions

Let `ρ` be the Gibbs state on the gauge-invariant states of the Kogut–Susskind Hamiltonian
`H = a Σ_e E_e² + Σ_e (t_e ψ†_x U_e ψ_y + h.c.) + β Σ_p (tr U_p + h.c.)` with one species of
massless fermions on a finite lattice, for a compact matrix group with matrices of determinant one
and **without a truncation of the links** (`LGT.YangMills.IsGaugeGibbs`). Let the lattice have a
reflection (`LGT.YangMills.LatticeReflection`), and let `f` be a function of the occupied modes of
the left half. Then

`tr (ρ f(s) f(ϑ s)‾) ≥ 0`, where `ϑ s` are the complements of the occupied modes of the right half,

if `β ≤ 0`, if the hopping amplitudes satisfy the conditions of
`LGT.YangMills.LatticeReflection.trace_exp_nonneg`, and if the squares consist of those of the left
half, their mirror images, and squares through two cut links
(`LGT.YangMills.IsGaugeGibbs.nonneg_of_reflection`).

*Proof.* The statement is proved for the Hamiltonian that is restricted to the states with an
electric energy of at most `r` on every link, and follows for `r → ∞`
(`LGT.IsThermalFamily.nonneg_of_cutoffs`).
-/

open ManyBody MeasureTheory Matrix LGT.FluxTail LGT.LocalCutoff LGT.RepFunctions LGT.FermionFock
open scoped lp InnerProductSpace TensorProduct Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites LatticeReflection

section Box

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {r : ℝ} {o : κ}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x}

omit [DecidableEq κ] [DecidableEq V] [DecidableEq E] [Fintype n] [LinearOrder n] [Fintype V]
  [Fintype E] in
theorem compressMatrix_extendL2_eq_siteBox {X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    {C : ℝ} (hX : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × Finset n)) X C) :
    compressMatrix (boxSites V E n o ev r) (extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) X) =
      siteBox o ev r X := by
  ext x y
  exact extendL2_ketL2_apply hX _ _

variable [Fintype {k // ev k ≤ r}]

variable (b ev r) in
/-- **A square in both orientations** below the cutoff. -/
def squareSum (p : Σ x : V, Λ.Path x x) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  ∑ i, (boxLine ev r b p.2 i i + boxLine ev r b p.2.reverse i i)

variable {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}

omit [Fintype {k // ev k ≤ r}] in
/-- The electric energy below the cutoff. -/
theorem diagonal_latticeEnergy (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (a : ℝ) :
    diagonal (fun x ↦ ((MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0)
      (boxSites V E n o ev r x) : ℝ) : ℂ)) = ∑ e, linkEnergy b ev r T V n e a := by
  have h1 : boxMatrix b (ev · ≤ r) (casimir T) =
      diagonal fun k : {k // ev k ≤ r} ↦ ((ev k : ℝ) : ℂ) := by
    ext k l
    rw [boxMatrix_apply, hev, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply,
      diagonal_apply]
    by_cases hkl : k = l
    · simp [hkl]
    · have h2 : (l : κ) ≠ k := fun h ↦ hkl (Subtype.ext h.symm)
      simp [hkl, h2]
  have h2 : ∀ e : E, oneSite e (boxMatrix b (ev · ≤ r) (casimir T)) =
      diagonal fun x : E → {k // ev k ≤ r} ↦ ((ev (x e) : ℝ) : ℂ) := fun e ↦ by
    have h3 : (fun e' ↦ if e' = e then boxMatrix b (ev · ≤ r) (casimir T) else 1) =
        fun e' ↦ diagonal fun k : {k // ev k ≤ r} ↦
          if e' = e then ((ev k : ℝ) : ℂ) else 1 := by
      funext e'
      by_cases he : e' = e
      · simp [he, h1]
      · simp [he]
    rw [oneSite, h3, piKronecker_diagonal]
    congr 1
    funext x
    simp
  ext x y
  simp only [linkEnergy, h2, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    diagonal_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true, one_mul, MatterLattice.latticeEnergy, boxSites_inl,
      Finset.sum_const_zero, add_zero]
    push_cast
    rfl
  · rw [ite_eq_right hxy]
    refine (Finset.sum_eq_zero fun e _ ↦ ?_).symm
    by_cases h3 : x.1 = y.1
    · have h4 : x.2 ≠ y.2 := fun h4 ↦ hxy (Prod.ext h3 h4)
      simp [h4]
    · simp [h3]

/-- **The Hamiltonian below the cutoff.** -/
theorem compressMatrix_sum_quarkTerm [Fintype P] {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hplaq : ∀ p, ((plaq p).2.steps.map Prod.fst).Nodup) (β : ℝ) (t : E → ℂ) (rk : V ↪ ℕ) :
    compressMatrix (boxSites V E n o ev r)
        (∑ i, quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i) =
      ∑ e, linkHop b ev r rk (Λ.src e) (Λ.dst e) e (t e) +
        (β : ℂ) • ∑ p, squareSum b ev r (plaq p) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hsum : ∀ (s : Finset (P ⊕ E)) (X : P ⊕ E → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
      ConfigL2 (E ⊕ V) (κ × Finset n)), compressMatrix (boxSites V E n o ev r) (∑ i ∈ s, X i) =
        ∑ i ∈ s, compressMatrix (boxSites V E n o ev r) (X i) := fun s X ↦ by
    ext x y
    simp only [compressMatrix_apply, Matrix.sum_apply, _root_.sum_apply, lp.coeFn_sum,
      Finset.sum_apply]
  have hterm : ∀ i, compressMatrix (boxSites V E n o ev r)
      (quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i) =
        Sum.elim (fun _ ↦ (β : ℂ)) t i • siteBox o ev r (fermionTerm b (basis n) Λ
          (fun _ ↦ matter D) (fun _ ↦ parity) rk plaq i) +
        star (Sum.elim (fun _ ↦ (β : ℂ)) t i) • siteBox o ev r (fermionTermAdjoint b (basis n) Λ
          (fun _ ↦ matter D) (fun _ ↦ parity) rk plaq i) := fun i ↦ by
    rw [← siteBox_smul, ← siteBox_smul, ← siteBox_add]
    exact compressMatrix_extendL2_eq_siteBox (hF.isL2Bounded_smul_add hUl rk _ i)
  rw [hsum, Fintype.sum_sum_type, add_comm, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hterm]
    exact congrArg₂ (· + ·) (congrArg _ (siteBox_fermionHopping_forward rk e))
      (congrArg _ (siteBox_fermionHopping_backward rk e))
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hrev : ((plaq p).2.reverse.steps.map Prod.fst).Nodup := by
      have h1 : (plaq p).2.reverse.steps.map Prod.fst =
          ((plaq p).2.steps.map Prod.fst).reverse := by
        rw [Lattice.Path.steps_reverse, List.map_reverse, List.map_map]
        rfl
      rw [h1]
      exact List.nodup_reverse.2 (hplaq p)
    have h2 : star ((β : ℂ)) = β := Complex.conj_ofReal β
    rw [hterm, squareSum, Finset.sum_add_distrib, smul_add]
    refine congrArg₂ (· + ·) (congrArg _ ?_) ((congrArg (· • _) h2).trans (congrArg _ ?_))
    · refine (siteBox_sum _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact siteBox_wilsonLine _ (hplaq p) i i
    · refine (siteBox_sum _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      exact siteBox_wilsonLine _ hrev i i

/-- A product of matrices below the cutoff, if the second operator does not leave the cutoff. -/
theorem compressMatrix_mul_of_conserve_right {A Z : Type*} [Fintype A] (j : A ↪ Z)
    {X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hX : ∀ a x, (∀ a', j a' ≠ x) → X (ketL2 (j a)) x = 0)
    (Y : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    compressMatrix j (Y * X) = compressMatrix j Y * compressMatrix j X := by
  classical
  ext a a'
  have h1 : X (ketL2 (j a')) = finiteL2 j fun c ↦ X (ketL2 (j a')) (j c) := by
    ext x
    by_cases hx : ∃ c, j c = x
    · obtain ⟨c, rfl⟩ := hx
      rw [finiteL2_apply]
    · push Not at hx
      rw [finiteL2_apply_of_notMem j _ hx, hX _ _ hx]
  rw [compressMatrix_apply, mul_apply_eq_comp, h1, apply_finiteL2]
  rfl

omit [DecidableEq κ] [Fintype {k // ev k ≤ r}] in
/-- **The gauge transformations below the cutoff.** They do not connect the configurations below the
cutoff with the others. -/
theorem gaugeL2_boxSites [DecidableEq ι] (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (g : V → G) :
    compressMatrix (boxSites V E n o ev r)
        (MatterSites.gaugeL2 b (basis n) Λ (fun _ : V ↦ matter D) g) =
          gaugeBox b ev r Λ.src Λ.dst g ∧
      (∀ a x, (∀ a', boxSites V E n o ev r a' ≠ x) →
        MatterSites.gaugeL2 b (basis n) Λ (fun _ : V ↦ matter D) g (ketL2 x)
          (boxSites V E n o ev r a) = 0) ∧
      ∀ a x, (∀ a', boxSites V E n o ev r a' ≠ x) →
        MatterSites.gaugeL2 b (basis n) Λ (fun _ : V ↦ matter D) g
          (ketL2 (boxSites V E n o ev r a)) x = 0 := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hbd := isL2Bounded_gauge (Λ := Λ) hl hr hF.unitary g
  have hent : ∀ x y, MatterSites.gaugeL2 b (basis n) Λ (fun _ : V ↦ matter D) g (ketL2 y) x =
      ∏ s, (b.tensorProduct (basis n)).repr (gaugeFactor Λ (fun _ : V ↦ matter D) g s
        (b.tensorProduct (basis n) (y s))) (x s) := fun x y ↦ by
    rw [MatterSites.gaugeL2, extendL2_ketL2_apply hbd]
    exact isSiteProduct_gauge g x y
  -- the entries of the factors
  have hlink : ∀ (e : E) (p q : κ × Finset n), (b.tensorProduct (basis n)).repr
      (gaugeFactor Λ (fun _ : V ↦ matter D) g (.inl e) (b.tensorProduct (basis n) q)) p ≠ 0 →
        ev p.1 = ev q.1 ∧ p.2 = q.2 := fun e p q h ↦ by
    change (b.tensorProduct (basis n)).repr ((leftHom D (g (Λ.src e)) *
      rightHom D (g (Λ.dst e))).rTensor (Fock n) (b.tensorProduct (basis n) q)) p ≠ 0 at h
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      show p = (p.1, p.2) from rfl, Module.Basis.tensorProduct_repr_tmul_apply] at h
    refine ⟨not_not.1 fun h1 ↦ right_ne_zero_of_smul h (repr_eq_zero_of_commute hev
      (commute_casimir_leftHom_mul_rightHom hT _ _) h1), not_not.1 fun h1 ↦
        left_ne_zero_of_smul h ?_⟩
    rw [(basis n).repr_self, Finsupp.single_eq_of_ne h1]
  have hvert : ∀ (v : V) (p q : κ × Finset n), (b.tensorProduct (basis n)).repr
      (gaugeFactor Λ (fun _ : V ↦ matter D) g (.inr v) (b.tensorProduct (basis n) q)) p ≠ 0 →
        p.1 = q.1 := fun v p q h ↦ by
    change (b.tensorProduct (basis n)).repr ((secondQ (D (g v))).lTensor (Space D)
      (b.tensorProduct (basis n) q)) p ≠ 0 at h
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
      show p = (p.1, p.2) from rfl, Module.Basis.tensorProduct_repr_tmul_apply] at h
    refine not_not.1 fun h1 ↦ right_ne_zero_of_smul h ?_
    rw [b.repr_self, Finsupp.single_eq_of_ne h1]
  have hrange : ∀ a x, (∀ s, (b.tensorProduct (basis n)).repr (gaugeFactor Λ
      (fun _ : V ↦ matter D) g s (b.tensorProduct (basis n) (x s)))
        (boxSites V E n o ev r a s) ≠ 0) ∨ (∀ s, (b.tensorProduct (basis n)).repr (gaugeFactor Λ
      (fun _ : V ↦ matter D) g s (b.tensorProduct (basis n) (boxSites V E n o ev r a s)))
        (x s) ≠ 0) → ∃ a', boxSites V E n o ev r a' = x := fun a x h ↦ by
    have h1 : ∀ e, ev (x (.inl e)).1 ≤ r ∧ (x (.inl e)).2 = ∅ := fun e ↦ by
      rcases h with h | h
      · obtain ⟨h2, h3⟩ := hlink e _ _ (h (.inl e))
        exact ⟨h2 ▸ (a.2 e).property, h3.symm⟩
      · obtain ⟨h2, h3⟩ := hlink e _ _ (h (.inl e))
        exact ⟨h2.symm ▸ (a.2 e).property, h3⟩
    have h2 : ∀ v, (x (.inr v)).1 = o := fun v ↦ by
      rcases h with h | h
      · exact (hvert v _ _ (h (.inr v))).symm
      · exact hvert v _ _ (h (.inr v))
    refine ⟨(fun v ↦ (x (.inr v)).2, fun e ↦ ⟨(x (.inl e)).1, (h1 e).1⟩), funext fun s ↦ ?_⟩
    rcases s with e | v
    · exact Prod.ext rfl (h1 e).2.symm
    · exact Prod.ext (h2 v).symm rfl
  refine ⟨?_, fun a x hx ↦ ?_, fun a x hx ↦ ?_⟩
  · rw [MatterSites.gaugeL2, compressMatrix_extendL2_eq_siteBox hbd]
    exact siteBox_gauge g
  · rw [hent]
    by_contra h0
    obtain ⟨a', ha'⟩ := hrange a x (.inl fun s ↦ Finset.prod_ne_zero_iff.1 h0 s (Finset.mem_univ s))
    exact hx a' ha'
  · rw [hent]
    by_contra h0
    obtain ⟨a', ha'⟩ := hrange a x (.inr fun s ↦ Finset.prod_ne_zero_iff.1 h0 s (Finset.mem_univ s))
    exact hx a' ha'

end Box

/-- The parity commutes with the functions of the occupied modes. -/
theorem parityMatrix_mul_diagonal {n V : Type*} [Fintype n] [LinearOrder n] [Fintype V]
    [DecidableEq V] (f : (V → Finset n) → ℂ) :
    parityMatrix n V * diagonal f = diagonal f * parityMatrix n V := by
  have h : fockMatrix (parity : Module.End ℂ (Fock n)) = diagonal fun s ↦ (-1 : ℂ) ^ s.card := by
    ext s t
    rw [fockMatrix_apply, parity_apply, involute_basis, map_smul, Finsupp.smul_apply,
      (basis n).repr_self, Finsupp.single_apply, diagonal_apply]
    by_cases hst : s = t
    · simp [hst]
    · simp [hst, Ne.symm hst]
  rw [parityMatrix]
  simp only [h, piKronecker_diagonal, diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

/-- The electric energy below the cutoff is gauge invariant. -/
theorem commute_gaugeBox_linkEnergy {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {r : ℝ}
    [DecidableEq κ] [Fintype {k // ev k ≤ r}] {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (src dst : E → V)
    (g : V → G) (e : E) (a : ℝ) :
    Commute (gaugeBox b ev r src dst g) (linkEnergy b ev r T V n e a) := by
  refine Commute.smul_right ?_ _
  rw [gaugeBox, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, oneSite, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (congrArg _ (funext fun e' ↦ ?_))
  split_ifs
  · have h1 := commute_casimir_leftHom_mul_rightHom (T := T) hT (g (src e')) (g (dst e'))
    rw [← boxMatrix_mul_of_commute_left hev h1, ← boxMatrix_mul_of_commute_right hev _ h1, h1.eq]
  · rw [Matrix.one_mul, Matrix.mul_one]

/-! ### The Gibbs state -/

section Gibbs

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}
  {VT ET P : Type*} {Λ : Lattice VT ET} {V C E : Type*} (R : LatticeReflection Λ V C E)
  [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype P] [Fintype V] [Fintype C]
  [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]
  {plaq : P → Σ x : VT, Λ.Path x x}

/-- **A function of the occupied modes of the left half times its mirror image**: the reflection
maps the occupied modes to their complements. -/
def reflectedObservable (f : (V → Finset n) → ℂ) (x : ET ⊕ VT → κ × Finset n) : ℂ :=
  f (fun v ↦ (x (.inr (R.vert (.inl v)))).2) *
    star (f fun v ↦ (x (.inr (R.vert (.inr v)))).2ᶜ)

/-- **The squares of a lattice with a reflection**: those of the left half, their mirror images, and
squares through two cut links in both orientations, below every cutoff. -/
def HasReflectedSquares [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (ev : κ → ℝ) (plaq : P → Σ x : VT, Λ.Path x x)
    (rk : VT → ℕ) (ζ : V → ℂ) {Q : Type*} [Fintype Q] (qe : Q → E) (qc qc' : Q → C) : Prop :=
  ∀ (r : ℝ) [Fintype {k // ev k ≤ r}],
    ∃ WL WR : Matrix ((V → Finset n) × (E → {k // ev k ≤ r}))
      ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ,
      R.halves (∑ p, squareSum b ev r (plaq p)) = WL ⊗ₖ 1 + 1 ⊗ₖ (1 ⊗ₖ WR) +
        ∑ q, ∑ τ, squareBox b ev r V R.dir (qe q) (qc q) (qc' q) τ ∧
      IsReflected (mirrorHalfPhase b hU ev r (R.halfRank rk) R.flip ζ) WL WR ∧
      Commute (parityMatrix n V ⊗ₖ 1) WL

omit [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET] [Fintype C] [Fintype E]
  [DecidableEq C] [DecidableEq E] in
omit [DecidableEq V] [Fintype V] in
theorem exists_norm_reflectedObservable_le [Finite V] (f : (V → Finset n) → ℂ) :
    ∃ C : ℝ, ∀ x : ET ⊕ VT → κ × Finset n, ‖reflectedObservable R f x‖ ≤ C := by
  classical
  have := Fintype.ofFinite V
  refine ⟨(∑ s, ‖f s‖) * ∑ s, ‖f s‖, fun x ↦ ?_⟩
  rw [reflectedObservable, norm_mul, norm_star]
  have h : ∀ s, ‖f s‖ ≤ ∑ s, ‖f s‖ := fun s ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s)
  exact mul_le_mul (h _) (h _) (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The observable below the cutoff in the two halves. -/
theorem reflectedObservable_mul_gluing [DecidableEq κ] {r : ℝ} [Fintype {k // ev k ≤ r}]
    {rk : V → ℕ} {ζ : V → ℂ} (f : (V → Finset n) → ℂ) :
    ((vertexPart (E := E) ev r (diagonal f) ⊗ₖ (1 : Matrix (C → {k // ev k ≤ r}) _ ℂ)) ⊗ₖ
        conjMatrix (vertexPart (E := E) ev r (diagonal f) ⊗ₖ 1)) *
          gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) =
      gluing (cutSplit b hU ev r R.dir) (mirrorHalfPhase b hU ev r rk R.flip ζ) *
        R.halves (compressMatrix (boxSites VT ET n o ev r)
          (diagonalL2 (reflectedObservable R f))) := by
  have h1 := LGT.sum_mul_gluing (κ := Unit) (w := cutSplit b hU ev r R.dir)
    (A := vertexPart (E := E) ev r (diagonal f)) (a := fun _ ↦ 1) (b := fun _ ↦ 1) (Z := 1)
    (by rw [Fintype.sum_unique, conjMatrix_one, one_kronecker_one, Matrix.one_mul,
      Matrix.mul_one])
    (isReflected_diagonal (E := E) (b := b) (hU := hU) (ev := ev) (r := r) (rk := rk)
      (σ := R.flip) (ζ := ζ) f)
  rw [Fintype.sum_unique] at h1
  refine h1.trans (congrArg _ ?_)
  obtain ⟨c, hc⟩ := exists_norm_reflectedObservable_le (κ := κ) (ET := ET) R f
  ext x y
  rw [halves_apply, compressMatrix_apply, diagonalL2_apply hc, ketL2_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [vertexPart, reflectedObservable, halvesConfig]
  · have h2 : boxSites VT ET n o ev r ((R.halvesConfig _ _).symm x) ≠
        boxSites VT ET n o ev r ((R.halvesConfig _ _).symm y) := fun h ↦
      hxy ((R.halvesConfig _ _).symm.injective ((boxSites VT ET n o ev r).injective h))
    rw [ite_eq_right h2, mul_zero]
    simp only [vertexPart, kroneckerMap_apply, diagonal_apply, Matrix.one_apply]
    by_contra h3
    refine hxy ?_
    simp only [mul_eq_zero, ite_eq_right_iff, not_or, not_forall, exists_prop] at h3
    obtain ⟨⟨⟨h4, -⟩, h5, -⟩, ⟨h6, -⟩, ⟨h7, -⟩, h8, -⟩ := h3
    exact Prod.ext (Prod.ext h4 h5) (Prod.ext h6 (Prod.ext h7 h8))

/-- **Reflection positivity of the Gibbs state** on the gauge-invariant states, without a truncation
of the links. The conditions are

* `det D = 1`, and an eigenbasis `b` of the electric energy;
* the vertices of the left half come first in the order `rk`, and those of the right half are
  ordered as their mirror images;
* `t_{e'} = -ζ̄_x ζ_y t_e` for the mirror image `e'` of a link `e` from `x` to `y`, and
  `t_{e'} = -ζ_x ζ̄_y t̄_e` if it is reversed, with phases `ζ`;
* the amplitude of a cut link at `v` for the hop to the left is `-i s τ_c ζ_v`, `τ_c ≥ 0`, with one
  sign `s` for all cut links;
* **`β ≤ 0`**, and the squares have the form `LGT.YangMills.HasReflectedSquares`. -/
theorem IsGaugeGibbs.nonneg_of_reflection [DecidableEq κ] {η : Type*} {c₀ : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c₀) (hT : IsColourBasis T)
    (hTh : ∀ a, (T a).val.IsHermitian) (hdet : ∀ g, (D g).det = 1) {f₀ : κ → ℕ}
    (hUl : IsUnitaryLink b f₀ (linkU D) (linkUrev D)) {rk : VT ↪ ℕ} (hrk : R.IsAdapted rk)
    (hne : ∀ e, R.src e ≠ R.dst e) (hplaq : ∀ p, ((plaq p).2.steps.map Prod.fst).Nodup)
    {a : ℝ} (ha : 0 ≤ a) (hev0 : ∀ k, 0 ≤ ev k) {t : ET → ℂ} {ζ : V → ℂ}
    (hζ : ∀ v, star (ζ v) * ζ v = 1)
    (ht : ∀ e, t (R.link (.inr (.inr e))) = if R.flip e then
      -(ζ (R.src e) * star (ζ (R.dst e))) * star (t (R.link (.inl e))) else
        -(star (ζ (R.src e)) * ζ (R.dst e)) * t (R.link (.inl e)))
    {s : ℝ} (hs : s * s = 1) {τ : C → ℝ} (hτ : ∀ c, 0 ≤ τ c)
    (hcut : ∀ c, R.outAmplitude t c = -(s * τ c * Complex.I) * ζ (R.foot c))
    {β b₀ : ℝ} (hβ : β ≤ 0) (hb₀ : 0 < b₀)
    {Q : Type*} [Fintype Q] {qe : Q → E} {qc qc' : Q → C} (hq : ∀ q, R.flip (qe q) = false)
    (hsq : HasReflectedSquares R b hU ev plaq rk ζ qe qc qc')
    {ψ : η → ConfigL2 (ET ⊕ VT) (κ × Finset n)} {lam p : η → ℝ} {z : ℝ}
    (h : IsGaugeGibbs b ev o Λ plaq (fun _ ↦ (β : ℂ)) t a rk b₀ ψ lam p z)
    (f : (V → Finset n) → ℂ) {x : ℂ}
    (hx : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, diagonalL2 (reflectedObservable R f) (ψ k)⟫_ℂ) x) :
    0 ≤ x := by
  classical
  obtain ⟨hth, hphys, hcomp⟩ := h
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := VT) hU
  have hterm : ∀ i, IsSelfAdjoint (quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i) := fun i ↦
    hF.isSelfAdjoint hUl rk i
  have hTs : IsSelfAdjoint (∑ i, quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i) :=
    isSelfAdjoint_sum _ fun i _ ↦ hterm i
  have hu : ∀ x : ET ⊕ VT → κ × Finset n,
      0 ≤ MatterLattice.latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x := fun x ↦ by
    simp only [MatterLattice.latticeEnergy, Finset.sum_const_zero, add_zero]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg ha (hev0 _)
  refine hth.nonneg_of_cutoffs hu hTs hb₀ (fun F ↦ ?_) hx
  -- the cutoff
  let r : ℝ := ∑ x ∈ F, ∑ e, ev (x (.inl e)).1
  let _ : Fintype {k // ev k ≤ r} := (hb.finite r).fintype
  obtain ⟨PL, Pg, h1, h2, h3, h4, h5, h6, h7⟩ := R.exists_gaugeProjection (r := r) hT hTh
    hb.casimir_eq hb.haarInner_eq hdet (rk := R.halfRank rk) hζ
  -- the projection commutes with the Hamiltonian
  have hPH : Commute Pg (diagonal (fun x ↦ ((MatterLattice.latticeEnergy ev (fun _ ↦ a)
      (fun _ _ ↦ 0) (boxSites VT ET n o ev r x) : ℝ) : ℂ)) + compressMatrix
        (boxSites VT ET n o ev r) (∑ i, quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i)) := by
    refine h6 _ fun g ↦ ?_
    obtain ⟨h8, h9, h10⟩ := gaugeL2_boxSites (Λ := Λ) (o := o) (r := r) hT
      hb.casimir_eq hl hr hU g
    refine Commute.add_right ?_ ?_
    · rw [diagonal_latticeEnergy hb.casimir_eq]
      exact Commute.sum_right _ _ _ fun e _ ↦
        commute_gaugeBox_linkEnergy hT hb.casimir_eq _ _ g e a
    · have h11 : Commute (MatterSites.gaugeL2 b (basis n) Λ (fun _ : VT ↦ matter D) g)
          (∑ i, quarkTerm b Λ plaq (fun _ ↦ (β : ℂ)) t rk i) :=
        Commute.sum_right _ _ _ fun i _ ↦ hF.commute_gaugeL2 hUl rk hl hr g i
      rw [← h8, Commute, SemiconjBy, ← compressMatrix_mul_of_conserve _ h9,
        ← compressMatrix_mul_of_conserve_right _ h10, h11.eq]
  refine ⟨_, inferInstance, inferInstance, boxSites VT ET n o ev r, Pg, ?_, h3, h4, ?_, ?_, ?_, ?_⟩
  · -- the kept configurations contain any given finite set of physical ones
    rintro x hxF ⟨k, hk⟩
    have h8 : ∀ s, idleValue o ∅ s x = 1 := fun s ↦ by
      by_contra h9
      exact hk ((hphys k).2 x s h9)
    have h9 : ∀ e, ev (x (.inl e)).1 ≤ r := fun e ↦
      (Finset.single_le_sum (f := fun e ↦ ev (x (.inl e)).1) (fun _ _ ↦ hev0 _)
        (Finset.mem_univ e)).trans (Finset.single_le_sum
          (f := fun x : ET ⊕ VT → κ × Finset n ↦ ∑ e, ev (x (.inl e)).1)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hev0 _) hxF)
    refine ⟨(fun v ↦ (x (.inr v)).2, fun e ↦ ⟨(x (.inl e)).1, h9 e⟩), funext fun s ↦ ?_⟩
    rcases s with e | v
    · have h10 : (x (.inl e)).2 = ∅ := by
        by_contra h10
        have h11 := h8 (.inl e)
        rw [idleValue, Sum.elim_inl, ite_eq_right h10] at h11
        norm_num at h11
      exact Prod.ext rfl h10.symm
    · have h10 : (x (.inr v)).1 = o := by
        by_contra h10
        have h11 := h8 (.inr v)
        rw [idleValue, Sum.elim_inr, ite_eq_right h10] at h11
        norm_num at h11
      exact Prod.ext h10.symm rfl
  · exact hPH
  · -- it fixes the eigenvectors
    intro k
    refine h7 _ fun g ↦ ?_
    obtain ⟨h8, h9, -⟩ := gaugeL2_boxSites (Λ := Λ) (o := o) (r := r) hT
      hb.casimir_eq hl hr hU g
    rw [← h8, compressMatrix_mulVec_of_conserve _ h9, (hphys k).1 g]
  · -- the vectors that it fixes are physical
    intro φ hφ
    refine hcomp _ ⟨fun g ↦ ?_, fun x s hx ↦ ?_⟩
    · obtain ⟨h8, -, h10⟩ := gaugeL2_boxSites (Λ := Λ) (o := o) (r := r) hT
        hb.casimir_eq hl hr hU g
      refine apply_finiteL2_of_conserve _ (fun a x hx h0 ↦ h0 (h10 a x hx)) ?_
      rw [h8]
      conv_lhs => rw [← hφ]
      rw [Matrix.mulVec_mulVec, h5, hφ]
    · refine finiteL2_apply_of_notMem _ _ fun a ha ↦ hx ?_
      rw [← ha]
      rcases s with e | v
      · simp [idleValue]
      · simp [idleValue]
  · -- reflection positivity below the cutoff
    obtain ⟨WL, WR, h8, h9, h10⟩ := hsq r
    have h11 := R.trace_exp_nonneg (r := r) hrk rk.injective hne hT hTh hb.casimir_eq
      hb.haarInner_eq (a := fun _ ↦ a) (fun _ ↦ rfl) hζ ht hs hτ hcut hβ hb₀.le hq h8 h9 h10
      (η := Unit) (P := fun _ ↦ PL)
      (O₀ := vertexPart (E := E) ev r (diagonal f) ⊗ₖ 1) (fun _ ↦ h1) (by
        rw [vertexPart, Commute, SemiconjBy]
        simp only [← mul_kronecker_mul, Matrix.one_mul]
        rw [parityMatrix_mul_diagonal])
      (P' := Pg) (O := compressMatrix (boxSites VT ET n o ev r)
        (diagonalL2 (reflectedObservable R f)))
      (by rw [Fintype.sum_unique]; exact h2)
      (reflectedObservable_mul_gluing (b := b) (ev := ev) (r := r) R f)
    have h12 := diagonal_latticeEnergy (V := VT) (E := ET) (n := n) (o := o) (r := r)
      hb.casimir_eq a
    have h13 := compressMatrix_sum_quarkTerm (b := b) (ev := ev) (Λ := Λ) (o := o) (r := r)
      (plaq := plaq) hUl hU
      hplaq β t rk
    have h14 := ((hPH.smul_right b₀).neg_right).exp_right
    rw [h14.eq, Matrix.mul_assoc]
    refine h11.trans_eq ?_
    congr 3
    rw [h12, h13, add_assoc, Complex.coe_smul]

end Gibbs

end YangMills

end LGT

end
