/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeInvariantPartition
import LGTLean.Examples.PatternWalls
import LGTLean.Models.YangMills.ChargeSector
import LGTLean.Models.YangMills.FluxReach
import LGTLean.Models.YangMills.IrrepLinkBasis
import LGTLean.Models.YangMills.PartialRotation
import LGTLean.Realization.FundamentalUniqueness
import LGTLean.Reduction.PatternLevels
import LGTLean.Reduction.ReferenceSector
import LGTLean.Reduction.StageEnlarge

/-!
# All energy levels of the pure gauge theory at strong coupling

Let `H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` be the Hamiltonian of the pure gauge theory of a
compact group of matrices on a finite lattice, without a cutoff of the links, on the
gauge-invariant states. At strong coupling, `|β_p| ≤ θ ≤ x₀ a`, **every** level of `H` above the
ground state is a level of the electric energy up to a relative error of the order `θ / a`:

`|E_k - E_0 - e_k| ≤ C (θ / a) e_k`, `k = 0, 1, 2, …`,

where `e_0 = 0 ≤ e_1 ≤ …` are the levels of `a Σ_e E_e²` with multiplicity
(`LGT.YangMills.exists_levels_pureGauge`). The constants depend on the group and on the number of
plaquettes at a link: neither on the size of the lattice nor on `k`. The levels are the eigenvalues
of `H` with multiplicity (`LGT.YangMills.exists_eigenvectors_pureGauge`).

*Proof.* `LGT.PatternGap.exists_levels`, with the state without flux as the only pattern. The
electric energy `a C(J)` of a link is split into `a ℓ(J)` and `a (C(J) - ℓ(J))`, with a number
`ℓ(J)` that determines the representation `J` (`LGT.YangMills.IsIrrepLabel`): a plaquette
reaches boundedly many representations of a link, uniformly in the initial one.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

section Links

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The gauge-invariant states of the links.** -/
def invariantLinks (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E) :
    Submodule ℂ (ConfigL2 E κ) :=
  ⨅ g : V → G, LinearMap.eqLocus (linksGaugeL2 b Λ g : ConfigL2 E κ →ₗ[ℂ] ConfigL2 E κ)
    LinearMap.id

theorem mem_invariantLinks {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
    {ψ : ConfigL2 E κ} : ψ ∈ invariantLinks b Λ ↔ ∀ g, linksGaugeL2 b Λ g ψ = ψ := by
  rw [invariantLinks, Submodule.mem_iInf]
  rfl

theorem isClosed_invariantLinks {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} :
    IsClosed (invariantLinks b Λ : Set (ConfigL2 E κ)) := by
  have h1 : (invariantLinks b Λ : Set (ConfigL2 E κ)) =
      ⋂ g, {f | linksGaugeL2 b Λ g f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_invariantLinks, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h1]
  exact isClosed_iInter fun g ↦ isClosed_eq (linksGaugeL2 b Λ g).continuous continuous_id

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {Λ : Lattice V E}

include hb

/-- The gauge transformations of the links are unitary. -/
theorem linksGaugeL2_mem_unitary (g : V → G) :
    linksGaugeL2 b Λ g ∈ unitary (ConfigL2 E κ →L[ℂ] ConfigL2 E κ) := by
  have h0 : ∀ g : V → G, linksGaugeL2 b Λ g * linksGaugeL2 b Λ g⁻¹ = 1 := fun g ↦ by
    refine ext_ketL2_apply fun x y ↦ ?_
    change linksGaugeL2 b Λ g (linksGaugeL2 b Λ g⁻¹ (ketL2 y)) x = ketL2 y x
    rw [← linksGaugeL2_mul hb, mul_inv_cancel, linksGaugeL2, map_one]
    have h1 := extendL2_toL2 (isL2Bounded_linksGauge (Λ := Λ) hb 1) (configBasis b V E y)
    rw [map_one] at h1
    rw [← toL2_basis_eq_ketL2 (b := configBasis b V E)]
    exact congrArg (fun f : ConfigL2 E κ ↦ f x) h1
  have h1 : star (linksGaugeL2 b Λ g) * linksGaugeL2 b Λ g = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (norm_linksGaugeL2 hb g)
  refine Unitary.mem_iff.2 ⟨h1, ?_⟩
  have h2 : star (linksGaugeL2 b Λ g) = linksGaugeL2 b Λ g⁻¹ := by
    rw [← mul_one (star _), ← h0 g, ← mul_assoc, h1, one_mul]
  rw [h2, h0]

/-- The gauge transformations commute with the plaquettes. -/
theorem commute_linksGaugeL2_magneticOperator (g : V → G) (β : ℂ) (q : Σ x : V, Λ.Path x x) :
    Commute (linksGaugeL2 b Λ g) (hb.magneticOperator β q.2.steps) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  change linksGaugeL2 b Λ g (hb.magneticOperator β q.2.steps f) =
    hb.magneticOperator β q.2.steps (linksGaugeL2 b Λ g f)
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun f ↦ linksGaugeL2 b Λ g (hb.magneticOperator β q.2.steps f) =
      hb.magneticOperator β q.2.steps (linksGaugeL2 b Λ g f)) f
    (isClosed_eq ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _))
      ((ContinuousLinearMap.continuous _).comp (ContinuousLinearMap.continuous _))) fun x ↦ ?_
  have h1 := isL2Bounded_linksGauge (Λ := Λ) hb g
  have h2 : Commute ((system Λ (noMatter V D)).gauge g : Module.End ℂ _)
      (∑ p, loopTerm (noMatter V D) (fun _ : Unit ↦ β) (fun _ ↦ q) p) := by
    have h3 : ∀ {v : V} (p : Λ.Path v v), Commute
        ((system Λ (noMatter V D)).gauge g : Module.End ℂ _)
        ((system Λ (noMatter V D)).wilsonLoop p) := fun p ↦ by
      have h4 := (system Λ (noMatter V D)).conj_gauge_wilsonLoop g p
      exact (Units.mul_inv_eq_iff_eq_mul _).1 h4
    exact Commute.sum_right _ _ _ fun p _ ↦
      ((h3 _).smul_right _).add_right ((h3 _).smul_right _)
  have h3 : ∀ x, hb.magneticOperator β q.2.steps (toL2 (configBasis b V E) x) =
      toL2 (configBasis b V E)
        ((∑ p, loopTerm (noMatter V D) (fun _ : Unit ↦ β) (fun _ ↦ q) p) x) := fun x ↦ by
    have h4 := hb.sum_magneticOperator_toL2 (Λ := Λ) (fun _ : Unit ↦ q) (fun _ ↦ β) x
    rwa [Fintype.sum_unique] at h4
  rw [h3, linksGaugeL2, extendL2_toL2 h1, extendL2_toL2 h1, h3]
  exact congrArg _ (LinearMap.congr_fun h2.eq x)

/-- The state without flux is gauge invariant. -/
theorem ketL2_vacuum_mem_invariantLinks :
    (ketL2 fun _ ↦ o : ConfigL2 E κ) ∈ invariantLinks b Λ := by
  classical
  refine mem_invariantLinks.2 fun g ↦ lp.ext (funext fun x ↦ ?_)
  obtain ⟨r, hr⟩ := hb.vacuum
  have h1 : ∀ g h : G, (leftHom D g * rightHom D h) (b o) = b o := fun g h ↦ by
    rw [hr]
    exact RepFunctions.ext fun u ↦ rfl
  rw [linksGaugeL2_ketL2 hb, ketL2_apply]
  simp only [h1, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : x = fun _ ↦ o
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun e _ ↦ ite_eq_left (by rw [h])
  · rw [ite_eq_right h]
    obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right fun h ↦ he h.symm)

/-! ### The reach of a plaquette -/

omit [Fintype V] [DecidableEq V] [μ.IsMulLeftInvariant] in
/-- A line raises a height of a link at most by its length. -/
theorem height_le_of_lineOperator_ne_zero {f : κ → ℕ}
    (hf : ∀ a a', RaisesBy b f 1 (linkU D a a')) (hf' : ∀ a a', RaisesBy b f 1 (linkUrev D a a'))
    (l : List (E × Bool)) (i j : n) {x y : E → κ} (h : hb.lineOperator l i j (ketL2 y) x ≠ 0)
    (e : E) : f (x e) ≤ f (y e) + l.length := by
  classical
  induction l generalizing i j x with
  | nil =>
    have h1 : x = y := by
      by_contra hne
      refine h ?_
      rw [IsLinkBasis.lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · change ketL2 y x = 0
        rw [ketL2_apply, ite_eq_right hne]
      · rfl
    rw [h1]
    exact Nat.le_add_right _ _
  | cons t l ih =>
    rw [IsLinkBasis.lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply,
      _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, hz, hzy⟩ := exists_ne_zero_of_apply_ne_zero
      (A := hb.linkOperator t i m) (φ := hb.lineOperator l m j (ketL2 y)) hm
    have h1 := ih m j hzy
    have h2 : f (x e) ≤ f (z e) + 1 := by
      have h3 : hb.linkOperator t i m (ketL2 z) =
          (b.repr (stepMatrix D t.2 i m (b (z t.1)))).sum fun k w ↦
            w • ketL2 (Function.update z t.1 k) :=
        siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) t.1 i m z
      rw [h3, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at hz
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have h4 : x = Function.update z t.1 k := by
        by_contra hne
        refine hk' ?_
        rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right hne, smul_zero]
      rw [h4]
      by_cases he : e = t.1
      · subst he
        rw [Function.update_self]
        have h5 := Finsupp.mem_support_iff.1 hk
        obtain ⟨t1, _ | _⟩ := t
        exacts [hf i m _ _ h5, hf' i m _ _ h5]
      · rw [Function.update_of_ne he]
        exact Nat.le_add_right _ _
    rw [List.length_cons]
    omega

omit [Fintype V] [DecidableEq V] [μ.IsMulLeftInvariant] in
/-- **A plaquette reaches at most `(M + 1)⁴` labels at every link.** -/
theorem exists_finset_label_magneticOperator {M : ℕ} {u : κ → ℝ} (hu : IsFluxLabel b ev o c M u)
    (w : ℝ) : ∃ S : Finset ℝ, S.card ≤ (M + 1) ^ 4 ∧ ∀ (β : ℂ) (l : List (E × Bool)),
      l.length = 4 → ∀ (x y : E → κ) (e : E), u (y e) = w →
        hb.magneticOperator β l (ketL2 y) x ≠ 0 → u (x e) ∈ S := by
  classical
  obtain ⟨f, S, hS, h0, hj, hf, hf'⟩ := hu.exists_height w 4
  refine ⟨S, hS, fun β l hl x y e hy hxy ↦ hj _ ?_⟩
  have key : ∀ l' : List (E × Bool), l'.length = 4 → hb.loopOperator l' (ketL2 y) x ≠ 0 →
      f (x e) ≤ 4 := fun l' hl' h ↦ by
    rw [IsLinkBasis.loopOperator, Matrix.trace, _root_.sum_apply, lp.coeFn_sum,
      Finset.sum_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := height_le_of_lineOperator_ne_zero hb hf hf' l' i i hi e
    rwa [h0 _ hy, zero_add, hl'] at h1
  by_cases h1 : hb.loopOperator l (ketL2 y) x = 0
  · refine key (reverseSteps l) (by simpa [reverseSteps] using hl) fun h2 ↦ hxy ?_
    change β * hb.loopOperator l (ketL2 y) x +
      star β * hb.loopOperator (reverseSteps l) (ketL2 y) x = 0
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  · exact key l hl h1

end Links

/-! ### The levels -/

section Levels

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {C ℓ : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}
  {M : ℕ}

/-- The electric energy of a link in two parts, `a ℓ(J)` and `a (C(J) - ℓ(J))`. -/
def splitEnergy {E : Type*} (C ℓ : ι → ℝ) (a : ℝ) (i : E × Bool) (x : E → Σ J, d J × d J) : ℝ :=
  if i.2 then a * ℓ (x i.1).1 else a * (C (x i.1).1 - ℓ (x i.1).1)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem sum_splitEnergy {E : Type*} [Fintype E] (a : ℝ) (x : E → Σ J, d J × d J) :
    ∑ i : E × Bool, splitEnergy C ℓ a i x = ∑ e, a * C (x e).1 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_bool]
  change a * ℓ _ + a * (C _ - ℓ _) = _
  ring

/-- A translation of a link does not change the representation. -/
theorem fst_eq_of_repr_leftRight_ne_zero (hR : IsIrrepBasis R b) (g h : G)
    {k l : Σ J, d J × d J} (hkl : b.repr ((leftHom D g * rightHom D h) (b l)) k ≠ 0) :
    k.1 = l.1 := by
  obtain ⟨J, i, j⟩ := l
  have h1 : ∀ i j, leftHom D g (b ⟨J, i, j⟩) ∈ isotypic b J := fun i j ↦ by
    rw [hR.leftHom_apply]
    exact Submodule.sum_mem _ fun i' _ ↦ Submodule.smul_mem _ _ (basis_mem_isotypic ⟨J, i', j⟩)
  suffices h : (leftHom D g * rightHom D h) (b ⟨J, i, j⟩) ∈ isotypic b J from
    mem_isotypic_iff.1 h k hkl
  rw [mul_apply_eq_comp, hR.rightHom_apply, map_sum]
  refine Submodule.sum_mem _ fun j' _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h1 i j')

/-- The strength of a plaquette relative to `θ / a`. -/
def plaquetteStrength (N M : ℕ) (c : ℝ) : ℝ :=
  ((M + 1) ^ 4 : ℕ) ^ 8 * (2 * (N : ℝ) ^ 5) / (c / 4)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The energies vanish in the state without flux. -/
theorem splitEnergy_vacuum {E : Type*} {a : ℝ} (hO : IsIrrepLabel b C ℓ o.1 c M) (i : E × Bool) :
    splitEnergy C ℓ a i (fun _ ↦ o) = 0 := by
  rcases i with ⟨e, _ | _⟩
  · change a * (C o.1 - ℓ o.1) = 0
    rw [hO.vacuum, hO.energy_vacuum, sub_self, mul_zero]
  · change a * ℓ o.1 = 0
    rw [hO.vacuum, mul_zero]

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The label vanishes in the state without flux only. -/
theorem eq_vacuum_of_label_eq_zero (hc : 0 < c) (hO : IsIrrepLabel b C ℓ o.1 c M)
    (ho : Subsingleton (d o.1)) {x : Σ J, d J × d J} (hx : ℓ x.1 = 0) : x = o := by
  have h1 : x.1 = o.1 := by
    by_contra h
    linarith [hO.le _ h]
  obtain ⟨J, αβ⟩ := x
  obtain rfl : J = o.1 := h1
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- The size of the family of the plaquettes relative to `θ / a`, at most `q` of them at a link. -/
def plaquetteFamilySize (N M q : ℕ) (c : ℝ) : ℝ :=
  (q + 1) * Real.exp (1 * (4 : ℕ)) * plaquetteStrength N M c

theorem plaquetteFamilySize_pos {N M q : ℕ} (hN : 0 < N) (hc : 0 < c) :
    0 < plaquetteFamilySize N M q c := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  rw [plaquetteFamilySize, plaquetteStrength]
  positivity

/-- **The plaquettes as a family of local operators relative to the electric energy**, in the form
that the theorems on Hamiltonians above one pattern need: the energies are the two parts of the
energies of the links, the pattern is the state without flux, and the supports are in a class `𝒮` of
sets of links that contains the plaquettes and the unions of its sets that meet, for example all
sets, or the connected ones. -/
theorem exists_family_pureGauge [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hO : IsIrrepLabel b C ℓ o.1 c M)
    (ho : Subsingleton (d o.1)) {q : ℕ} {V E P : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
    {β : P → ℂ} {a θ : ℝ} (h4 : ∀ p, (plaq p).2.steps.length = 4)
    (hq : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ q) (ha : 0 < a)
    (hθ : 0 ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ θ) {𝒮 : Set (Finset E)}
    (h𝒮 : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) (hplaq : ∀ p, (plaq p).2.links ∈ 𝒮) :
    ∃ (𝒞 : Finset E → Submodule ℂ (ConfigL2 E (Σ J, d J × d J) →L[ℂ]
        ConfigL2 E (Σ J, d J × d J)))
      (Vt : Finset E → ConfigL2 E (Σ J, d J × d J) →L[ℂ] ConfigL2 E (Σ J, d J × d J))
      (v : Finset E → ℝ),
      (∀ (i : E × Bool) (x : E → Σ J, d J × d J), splitEnergy C ℓ a i x = 0 ∨
        a * c / 4 ≤ splitEnergy C ℓ a i x) ∧
      (∀ n₀, IsPatternSpace (splitEnergy C ℓ a) (fun i : E × Bool ↦ {i.1}) 𝒞 n₀) ∧
      (∀ X, ∀ A ∈ 𝒞 X, ∀ x y, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) ∧
      (∀ X, ∀ A ∈ 𝒞 X, A ≠ 0 → X ∈ 𝒮) ∧
      (∀ X, ∀ A ∈ 𝒞 X, ∀ ψ ∈ invariantLinks b Λ, A ψ ∈ invariantLinks b Λ) ∧
      IsBoundedFamily (splitEnergy C ℓ a) (fun i : E × Bool ↦ {i.1}) (a * c / 4) 𝒞 Vt v ∧
      (∀ X, IsSelfAdjoint (Vt X)) ∧
      HasWeight 1 v (plaquetteFamilySize (Fintype.card n) M q c * (θ / a)) ∧
      ∑ X, Vt X = ∑ p, hb.magneticOperator (β p) (plaq p).2.steps ∧
      ∀ p (z : ℂ), hb.magneticOperator z (plaq p).2.steps ∈ 𝒞 (plaq p).2.links ∧
        HasEnergyColumn (splitEnergy C ℓ a) (fun i : E × Bool ↦ {i.1}) (a * c / 4) (plaq p).2.links
          (hb.magneticOperator z (plaq p).2.steps)
          (plaquetteStrength (Fintype.card n) M c * (‖z‖ / a)) := by
  set w := plaquetteStrength (Fintype.card n) M c with hw
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hw0 : 0 < w := by
    rw [hw, plaquetteStrength]
    positivity
  classical
  have hne : Nonempty (Σ J, d J × d J) := ⟨o⟩
  -- the energies
  have hℓo := fun x hx ↦ eq_vacuum_of_label_eq_zero hc hO ho (x := x) hx
  have hJ : 0 < a * c / 4 := by positivity
  have hh : ∀ (i : E × Bool) (x : E → Σ J, d J × d J), splitEnergy C ℓ a i x = 0 ∨
      a * c / 4 ≤ splitEnergy C ℓ a i x := by
    rintro ⟨e, s⟩ x
    by_cases hx : x e = o
    · refine .inl ?_
      cases s
      · change a * (C (x e).1 - ℓ (x e).1) = 0
        rw [hx, hO.vacuum, hO.energy_vacuum, sub_self, mul_zero]
      · change a * ℓ (x e).1 = 0
        rw [hx, hO.vacuum, mul_zero]
    · refine .inr ?_
      have h1 : (x e).1 ≠ o.1 := fun h ↦ hx (hℓo _ (by rw [h, hO.vacuum]))
      cases s
      · change _ ≤ a * (C (x e).1 - ℓ (x e).1)
        have h2 : c ≤ C (x e).1 := hb.le_ev _ hx
        have h3 := hO.le_half (x e).1
        nlinarith
      · change _ ≤ a * ℓ (x e).1
        have h2 := hO.le _ h1
        nlinarith
  let I : E × Bool → Finset E := fun i ↦ {i.1}
  have hI : ∀ i, (I i).Nonempty := fun i ↦ Finset.singleton_nonempty _
  have hhI : ∀ (i : E × Bool) (x y : E → Σ J, d J × d J), (∀ e ∈ I i, x e = y e) →
      splitEnergy C ℓ a i x = splitEnergy C ℓ a i y := fun i x y h ↦ by
    rw [splitEnergy, splitEnergy, h i.1 (Finset.mem_singleton_self _)]
  -- the symmetries
  let 𝒲 : Set (ConfigL2 E (Σ J, d J × d J) →L[ℂ] ConfigL2 E (Σ J, d J × d J)) :=
    Set.range (linksGaugeL2 b Λ)
  have h𝒲 : ∀ U ∈ 𝒲, ∀ (i : E × Bool) (x y : E → Σ J, d J × d J), U (ketL2 y) x ≠ 0 →
      splitEnergy C ℓ a i x = splitEnergy C ℓ a i y := by
    rintro _ ⟨g, rfl⟩ i x y hxy
    rw [linksGaugeL2_ketL2 hb] at hxy
    have h1 := fst_eq_of_repr_leftRight_ne_zero hR _ _
      (Finset.prod_ne_zero_iff.1 hxy i.1 (Finset.mem_univ _))
    rw [splitEnergy, splitEnergy, h1]
  let p₀ : E → (Σ J, d J × d J) → ZMod 2 := fun _ _ ↦ 0
  let r₀ : E → E → Prop := fun _ _ ↦ False
  have : DecidableRel r₀ := fun _ _ ↦ inferInstanceAs (Decidable False)
  have hr : IsOddOrder (X := fun _ : E ↦ Σ J, d J × d J) p₀ r₀ :=
    fun _ _ _ _ _ h ↦ absurd h zero_ne_one
  have h𝒞 : ∀ n₀, IsPatternSpace (splitEnergy C ℓ a) I
      (symmetricSpace (splitEnergy C ℓ a) I p₀ r₀ 𝒮 𝒲) n₀ := fun n₀ ↦
    isPatternSpace_of_single_of_class (p := fun _ ↦ o) h𝒮 hr
      (by rintro _ ⟨g, rfl⟩; exact linksGaugeL2_mem_unitary hb g) hhI h𝒲
      (fun X _ x hx e he ↦ hℓo _ (by
        have h1 : a * ℓ (x e).1 = 0 := hx (e, true) (Finset.singleton_subset_iff.2 he)
        exact (mul_eq_zero.1 h1).resolve_left ha.ne')) n₀
  -- the plaquettes
  have hsteps : ∀ p, ∀ t ∈ (plaq p).2.steps, t.1 ∈ (plaq p).2.links := fun p t ht ↦
    (Lattice.Path.mem_links_iff _).2 (List.mem_map_of_mem (f := Prod.fst) ht)
  have hcard : ∀ p, (plaq p).2.links.card ≤ 4 := fun p ↦
    (Lattice.Path.card_links_le_length _).trans (by rw [← h4 p, Lattice.Path.length_steps])
  have hreg : ∀ p (z : ℂ), hb.magneticOperator z (plaq p).2.steps ∈
      (configNet E (Σ J, d J × d J)).region (plaq p).2.links := fun p z ↦
    hb.magneticOperator_mem (hsteps p) _
  have hmem : ∀ p (z : ℂ), hb.magneticOperator z (plaq p).2.steps ∈
      symmetricSpace (splitEnergy C ℓ a) I p₀ r₀ 𝒮 𝒲 (plaq p).2.links := fun p z ↦ by
    have h1 : hb.magneticOperator z (plaq p).2.steps ∈ fermionRegion p₀ r₀ (plaq p).2.links :=
      MatterSites.mem_fermionRegion_of_configNet (hreg p z) fun _ _ _ _ ↦ rfl
    refine (mem_symmetricSpace (hplaq p)).2 ⟨h1, fun i hi x y hxy ↦ ?_, ?_⟩
    · refine hhI i x y fun e he ↦ ?_
      by_contra hne
      refine hxy (apply_eq_zero_of_mem_fermionRegion h1 ⟨e, fun h ↦ hi ?_, hne⟩)
      exact Finset.singleton_subset_iff.2 (Finset.mem_singleton.1 he ▸ h)
    · rintro _ ⟨g, rfl⟩
      exact commute_linksGaugeL2_magneticOperator hb g z (plaq p)
  have hcol : ∀ p (z : ℂ), HasEnergyColumn (splitEnergy C ℓ a) I (a * c / 4) (plaq p).2.links
      (hb.magneticOperator z (plaq p).2.steps) (w * (‖z‖ / a)) := fun p z ↦ by
    have h1 : ‖hb.magneticOperator z (plaq p).2.steps‖ ≤ 2 * ‖z‖ * (Fintype.card n : ℝ) ^ 5 := by
      refine (hb.norm_magneticOperator_le _ _).trans ?_
      rw [h4 p]
    have hu := hO.isFluxLabel ho
    choose S hS hS' using exists_finset_label_magneticOperator (E := E) hb hu
    have hℓC : ∃ φ : ℝ → ℝ, ∀ J, C J = φ (ℓ J) :=
      ⟨fun r ↦ if h : ∃ J, ℓ J = r then C h.choose else 0, fun J ↦ by
        have h : ∃ J', ℓ J' = ℓ J := ⟨J, rfl⟩
        simp only [dite_eq_left h]
        rw [hO.injective h.choose_spec]⟩
    obtain ⟨φ, hφ⟩ := hℓC
    have h2 := hasColumn_energyLabel_of_reach (h := splitEnergy C ℓ a) (I := I)
      (X := (plaq p).2.links) h1 (m := (M + 1) ^ 4) (q := 8) (Nat.one_le_pow _ _ (Nat.succ_pos _))
      ?_ fun l ↦ ?_
    · refine (hasEnergyColumn_of_const hJ (by positivity) h2).mono fun l ↦ le_of_eq ?_
      rw [hw, plaquetteStrength]
      field_simp
    · let φ' : {i : E × Bool // I i ⊆ (plaq p).2.links} → (plaq p).2.links × Bool := fun i ↦
        (⟨i.val.1, Finset.singleton_subset_iff.1 i.property⟩, i.val.2)
      have hφ' : Function.Injective φ' := fun i j hij ↦ by
        have h3 := congrArg (fun z ↦ (z.1.val, z.2)) hij
        exact Subtype.ext h3
      calc _ ≤ Nat.card ((plaq p).2.links × Bool) := Nat.card_le_card_of_injective φ' hφ'
        _ = (plaq p).2.links.card * 2 := by simp
        _ ≤ 8 := by have := hcard p; omega
    · refine ⟨fun i ↦ (S (l (i.1, true) / a)).image fun r ↦
        if i.2 then a * r else a * (φ r - r), fun i ↦ Finset.card_image_le.trans (hS _),
          fun x y hy hxy i hi ↦ ?_⟩
      have h3 : ℓ (y i.1).1 = l (i.1, true) / a := by
        have h5 : l (i.1, true) = a * ℓ (y i.1).1 := by
          rw [← hy, energyLabel, ite_eq_left hi]
          rfl
        rw [h5, mul_div_cancel_left₀ _ ha.ne']
      refine Finset.mem_image.2 ⟨_, hS' _ z _ (h4 p) x y i.1 h3 hxy, ?_⟩
      rw [splitEnergy, hφ]
  -- the interaction
  let Vt : Finset E → ConfigL2 E (Σ J, d J × d J) →L[ℂ] ConfigL2 E (Σ J, d J × d J) :=
    fun X ↦ ∑ p with (plaq p).2.links = X, hb.magneticOperator (β p) (plaq p).2.steps
  have hVs : ∑ X, Vt X = ∑ p, hb.magneticOperator (β p) (plaq p).2.steps :=
    Finset.sum_fiberwise _ _ _
  have hV : IsBoundedFamily (splitEnergy C ℓ a) I (a * c / 4)
      (symmetricSpace (splitEnergy C ℓ a) I p₀ r₀ 𝒮 𝒲) Vt
        fun X ↦ ∑ p with (plaq p).2.links = X, w * (θ / a) := by
    refine ⟨fun X ↦ Submodule.sum_mem _ fun p hp ↦ ?_,
      fun X ↦ Finset.sum_nonneg fun _ _ ↦ by positivity, fun X ↦ ?_⟩
    · rw [← (Finset.mem_filter.1 hp).2]
      exact hmem p _
    · refine (hasColumn_sum _ fun p hp ↦ ?_).mono fun l ↦ le_of_eq (Finset.sum_mul _ _ _).symm
      have h1 : HasEnergyColumn (splitEnergy C ℓ a) I (a * c / 4) (plaq p).2.links
          (hb.magneticOperator (β p) (plaq p).2.steps) (w * (θ / a)) :=
        (hcol p (β p)).mono fun l ↦ by
          have := hβ p
          gcongr
      rw [(Finset.mem_filter.1 hp).2] at h1
      exact h1
  have hW : HasWeight 1 (fun X ↦ ∑ p with (plaq p).2.links = X, w * (θ / a)) 
      (plaquetteFamilySize (Fintype.card n) M q c * (θ / a)) :=
    (hasWeight_termFamily hcard hq zero_le_one (by positivity)).mono
      (fun X ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) le_rfl (by
        rw [plaquetteFamilySize, ← hw, mul_assoc _ w]
        gcongr
        linarith)
  refine ⟨symmetricSpace (splitEnergy C ℓ a) I p₀ r₀ 𝒮 𝒲, Vt, _, hh, h𝒞, fun X A hA x y hxy ↦ ?_,
    fun X A hA hA0 ↦ ?_, fun X A hA ψ hψ ↦ ?_, hV,
    fun X ↦ isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _, hW, hVs,
    fun p z ↦ ⟨hmem p z, hcol p z⟩⟩
  · by_cases hX : X ∈ 𝒮
    · exact apply_eq_zero_of_mem_fermionRegion ((mem_symmetricSpace hX).1 hA).1 hxy
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      rfl
  · by_contra hX
    exact hA0 (eq_zero_of_mem_symmetricSpace hX hA)
  · by_cases hX : X ∈ 𝒮
    · refine mem_invariantLinks.2 fun g ↦ ?_
      have h1 := ((mem_symmetricSpace hX).1 hA).2.2 _ ⟨g, rfl⟩
      have h2 : linksGaugeL2 b Λ g (A ψ) = A (linksGaugeL2 b Λ g ψ) :=
        DFunLike.congr_fun h1.eq ψ
      rw [h2, mem_invariantLinks.1 hψ g]
    · rw [eq_zero_of_mem_symmetricSpace hX hA]
      exact Submodule.zero_mem _

/-- **All energy levels of the pure gauge theory at strong coupling.** Let `b` be an orthonormal
basis of matrix elements of the irreducible representations `J` of the compact group, with the
electric energies `C(J)`, `C(J) ≥ c > 0` for the nontrivial ones. There are `x₀ > 0` and `K ≥ 0`
that depend on the group and on `q` only, with the following property. On a finite lattice let the
plaquettes have four steps, let at most `q` of them contain a given link, and let `0 < a`,
`|β_p| ≤ θ ≤ x₀ a`. Then the levels `E_k` of
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` on the gauge-invariant states, without a cutoff of the
links, satisfy

`|E_k - E_0 - e_k| ≤ K (θ / a) e_k`

for the levels `e_k` of `a Σ_e E_e²`, for every `k` for which there are `k + 1` independent
gauge-invariant states. -/
theorem exists_levels_pureGauge [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hO : IsIrrepLabel b C ℓ o.1 c M)
    (ho : Subsingleton (d o.1)) (q : ℕ) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ K * x₀ ≤ 1 / 4 ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
      {β : P → ℂ} {a θ : ℝ}, (∀ p, (plaq p).2.steps.length = 4) →
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ q) → 0 < a → 0 ≤ θ →
      θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
      ∀ k : ℕ, (levelBounds (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k).Nonempty →
        |level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) k -
          level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) 0 -
          level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k| ≤
        K * (θ / a) * level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k := by
  obtain ⟨a₀, K₀, ha₀, hK₀, hKa, H⟩ := exists_levels (κ₀ := 1) one_pos
  set K₁ : ℝ := plaquetteFamilySize (Fintype.card n) M q c with hK₁
  have hK₁0 : 0 < K₁ := plaquetteFamilySize_pos Fintype.card_pos hc
  refine ⟨a₀ / K₁, K₀ * K₁, by positivity, by positivity, ?_, ?_⟩
  · calc K₀ * K₁ * (a₀ / K₁) = K₀ * a₀ := by field_simp
      _ ≤ 1 / 4 := hKa
  intro V E P _ _ _ _ _ Λ plaq β a θ h4 hq ha hθ hθx hβ k hk
  obtain ⟨𝒞, Vt, v, hh, h𝒞, -, -, hinv, hV, hVsa, hW, hVs, -⟩ := exists_family_pureGauge
    (𝒮 := Set.univ) hc hR hb hO ho h4 hq ha hθ hβ (fun _ _ _ _ _ ↦ Set.mem_univ _)
      fun _ ↦ Set.mem_univ _
  have hsmall : K₁ * (θ / a) ≤ a₀ := by
    have h1 : θ / a ≤ a₀ / K₁ := (div_le_iff₀ ha).2 hθx
    calc K₁ * (θ / a) ≤ K₁ * (a₀ / K₁) := mul_le_mul_of_nonneg_left h1 hK₁0.le
      _ = a₀ := by field_simp
  have key := H (h := splitEnergy C ℓ a) (by positivity : 0 < a * c / 4) hh
    (fun i ↦ Finset.singleton_nonempty _) h𝒞 hV hVsa hW (by positivity) hsmall (p := fun _ ↦ o)
    (F := invariantLinks b Λ) (splitEnergy_vacuum hO)
    isClosed_invariantLinks (ketL2_vacuum_mem_invariantLinks hb) hinv k
  simp only [hVs, sum_splitEnergy] at key
  exact (key hk).trans (le_of_eq (congrArg (· * _) (mul_assoc _ _ _).symm))

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- Finitely many configurations have an electric energy below a given number. -/
theorem tendsto_electricEnergy {E : Type*} [Fintype E] {a : ℝ} (ha : 0 < a) (hC : ∀ J, 0 ≤ C J)
    (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite) :
    Filter.Tendsto (fun x : E → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) Filter.cofinite
      Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun r ↦ ?_
  rw [Filter.eventually_cofinite]
  refine (Set.Finite.pi' (t := fun _ : E ↦ {k : Σ J, d J × d J | C k.1 ≤ r / a})
    fun _ ↦ hfin _).subset fun x hx e ↦ ?_
  have h1 : a * C (x e).1 ≤ ∑ e, a * C (x e).1 :=
    Finset.single_le_sum (f := fun e ↦ a * C (x e).1) (fun e _ ↦ mul_nonneg ha.le (hC _))
      (Finset.mem_univ e)
  have h2 : ∑ e, a * C (x e).1 < r := not_le.1 hx
  change C (x e).1 ≤ r / a
  rw [le_div_iff₀ ha]
  linarith

/-- An operator that does not change `f` and fixes `ψ` fixes `e^{-i s f} ψ`. -/
theorem apply_phase_eq_self {X : Type*} {U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {f : X → ℝ}
    (hU : ∀ x y, U (ketL2 y) x ≠ 0 → f x = f y) (s : ℝ) {ψ : ℓ²(X, ℂ)} (hψ : U ψ = ψ) :
    U (LGT.UniformTrotter.phase f s ψ) = LGT.UniformTrotter.phase f s ψ := by
  refine lp.ext (funext fun x ↦ ?_)
  have h1 := apply_eq_mul_of_forall_ne_zero (U := U)
    (f := fun x ↦ Complex.exp (((-(s * f x) : ℝ) : ℂ) * Complex.I))
    (g := fun x ↦ Complex.exp (((-(s * f x) : ℝ) : ℂ) * Complex.I))
    (fun x y hxy ↦ by rw [hU x y hxy]) (LGT.UniformTrotter.phase_apply f s ψ) x
  rw [h1, hψ, LGT.UniformTrotter.phase_apply]

/-- **The levels are the eigenvalues of the Hamiltonian** of the pure gauge theory on the
gauge-invariant states, for all couplings `a > 0` and `β_p`: there are `m` orthonormal
gauge-invariant eigenvectors with the first `m` levels as eigenvalues, and the energy of a
gauge-invariant state that is orthogonal to them is at least the next level. -/
theorem exists_eigenvectors_pureGauge (hc : 0 ≤ c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) {V E P : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) {a : ℝ} (ha : 0 < a) {m : ℕ}
    (hm : ∀ j < m, (levelBounds (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 j).Nonempty) :
    ∃ Ψ : Fin m → ConfigL2 E (Σ J, d J × d J), (∀ j, Ψ j ∈ invariantLinks b Λ) ∧
      Orthonormal ℂ Ψ ∧
      (∀ (j : Fin m) x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ j x +
        (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Ψ j) x =
          level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) j * Ψ j x) ∧
      ∀ w ∈ invariantLinks b Λ, (∀ i, ⟪Ψ i, w⟫_ℂ = 0) → ∀ z : ConfigL2 E (Σ J, d J × d J),
        (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) w x) →
        level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) m * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re := by
  have hC : ∀ k : Σ J, d J × d J, 0 ≤ C k.1 := fun k ↦ by
    by_cases h : k = o
    · rw [h]; exact hb.ev_vacuum.ge
    · exact hc.trans (hb.le_ev k h)
  have hC' : ∀ J, 0 ≤ C J := fun J ↦ by
    obtain ⟨i⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    exact hC ⟨J, i, i⟩
  have := (isClosed_invariantLinks (b := b) (Λ := Λ)).completeSpace_coe
  have hsym : ∀ (g : V → G) (x y : E → Σ J, d J × d J), linksGaugeL2 b Λ g (ketL2 y) x ≠ 0 →
      ∑ e, a * C (x e).1 = ∑ e, a * C (y e).1 := fun g x y hxy ↦ by
    rw [linksGaugeL2_ketL2 hb] at hxy
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [fst_eq_of_repr_leftRight_ne_zero hR _ _
        (Finset.prod_ne_zero_iff.1 hxy e (Finset.mem_univ _))]
  have hlim := tendsto_electricEnergy (E := E) ha hC' hb.finite
  refine exists_eigenvectors_level (m := 0) (S := Set.univ)
    (B := fun N : ℕ ↦ {x : E → Σ J, d J × d J | ∑ e, a * C (x e).1 ≤ N})
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg ha.le (hC _)) hlim (fun _ _ ↦ rfl)
    (fun _ _ x hx ↦ absurd (Set.mem_univ x) hx)
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) (fun ψ hψ ↦ ?_)
    (fun s ψ hψ ↦ ?_) (fun N ↦ ?_) (fun N N' h x (hx : _ ≤ (N : ℝ)) ↦
      show _ ≤ (N' : ℝ) from hx.trans (Nat.cast_le.2 h))
    (fun x ↦ exists_nat_ge (∑ e, a * C (x e).1)) fun j hj ↦ levelBounds_nonempty (hm j hj)
  · rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun p _ ↦ mem_invariantLinks.2 fun g ↦ ?_
    refine (DFunLike.congr_fun
      (commute_linksGaugeL2_magneticOperator hb g (β p) (plaq p)).eq ψ).trans ?_
    exact congrArg (hb.magneticOperator (β p) (plaq p).2.steps) (mem_invariantLinks.1 hψ g)
  · exact mem_invariantLinks.2 fun g ↦
      apply_phase_eq_self (hsym g) s (mem_invariantLinks.1 hψ g)
  · have h1 := Filter.eventually_cofinite.1 (hlim.eventually_gt_atTop (N : ℝ))
    simpa only [not_lt] using h1

end Levels

end YangMills

end LGT

end
