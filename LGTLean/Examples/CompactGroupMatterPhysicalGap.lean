/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Models.YangMills.MatterSitesSymmetry

/-!
# The area law for a compact gauge group with matter from a gap on the gauge-invariant states

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + β̄_p tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`
be the Hamiltonian of a compact matrix group with matter on the square lattice, on the untruncated
link spaces. The matter has finitely many states at a vertex, operators at different vertices
commute, and the mass `M_v` is diagonal and gauge invariant. **There is no condition on the size of
the couplings or of the mass**: only `0 < a₀ ≤ a_e ≤ a₁`, and bounds `B` and `M₁` of the others.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap`). Let
`Ω` be a gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let
the electric energy of every link be larger than `ε` with probability at most `1/4`. Then the
entropy of `Ω` on the links and the matter at the vertices of a set `A` is at most `C |∂A|`, with
`C` a function of the bounds, of `Δ` and of `ε`, not of the size of the lattice, `Ω` or `A`.

**There are two hypotheses on the ground state.** Neither is proved here.

* The gap on the gauge-invariant states. Nothing is assumed about the energy of states with static
  charges.
* The bound of the electric energy of the links. That it follows from the gap is not proved here,
  and not claimed; for the theory without matter and for a gap on all states it does, see
  `docs/conjectures/physical_gap.md`.

*The space.* As in `LGTLean/Examples/CompactGroupMatter.lean`, every site has the states `κ × m`, of
which one factor is idle. The physical states vanish unless all idle factors are in the idle state
(`LGT.YangMills.MatterSites.physicalSubspace`), so they are the gauge-invariant states of the links
and the matter, and the entropies are those without the idle factors
(`LGT.YangMills.MatterSites.configEntropy_eq_active`). The state `μ₀` is only the idle state of the
matter factor of a link: nothing is assumed about its charge or its mass at a vertex.

*Proof.* The gauge transformations at the vertices are a local symmetry of a planar Hamiltonian
(`LGT.YangMills.MatterSites.isUnitaryProductFamily`), and
`LGT.LocalCutoff.exists_configEntropy_le_of_height_le` applies. The reduction to a planar
Hamiltonian is `LGT.YangMills.IsLinkBasis.exists_planar_of_physical_gap`; it is also used for
projected entangled pair states (`LGTLean/Examples/CompactGroupMatterPhysicalGapPEPS.lean`). The
mass, which need not have a lowest state common to all vertices, is a bounded term
(`LGT.YangMills.MatterSites.massTerm_apply`).

**Not covered**: fermions, see `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ComplexConjugate

noncomputable section

namespace LGT

namespace FluxTail

/-- **A bounded diagonal operator may be counted as a part of the energy or of the interaction**,
and the energy matters on the functions of the subspace only. -/
theorem IsGappedGroundStateOn.of_diagonal {X : Type*} {K : Submodule ℂ ℓ²(X, ℂ)} {d d' g : X → ℝ}
    {T Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hQ : ∀ ψ x, Q ψ x = (g x : ℂ) * ψ x)
    (hd : ∀ ψ ∈ K, ∀ x, ψ x ≠ 0 → d x = d' x + g x) :
    IsGappedGroundStateOn K d' (T + Q) Ω E₀ Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [_root_.add_apply, lp.coeFn_add, Pi.add_apply, hQ, ← h.eigen x]
    by_cases hx : Ω x = 0
    · simp [hx]
    · rw [hd Ω h.mem x hx]
      push_cast
      ring
  gap y hy hy' h0 := by
    refine (h.gap y hy hy' h0).trans (le_of_eq ?_)
    have h1 : (⟪y, Q y⟫_ℂ).re = ∑' x, g x * ‖y x‖ ^ 2 := by
      rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner y (Q y))]
      refine tsum_congr fun x ↦ ?_
      rw [hQ, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [_root_.add_apply, inner_add_right, Complex.add_re, h1, ← add_assoc,
      add_right_comm, ← (summable_diag hy' d').tsum_add (summable_diag hy' g)]
    congr 1
    refine tsum_congr fun x ↦ ?_
    by_cases hx : y x = 0
    · simp [hx]
    · rw [hd y hy x hx]
      ring

end FluxTail

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}

/-! ### The mass as a bounded term -/

/-- The phase `e^{iθ}` with `M₁ cos θ = r`. -/
def massPhase (M₁ r : ℝ) : ℂ := Complex.exp (Real.arccos (r / M₁) * Complex.I)

theorem massPhase_mul_conj (M₁ r : ℝ) : conj (massPhase M₁ r) * massPhase M₁ r = 1 := by
  rw [Complex.conj_mul', massPhase, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem mul_massPhase_add {M₁ r : ℝ} (h : |r| ≤ M₁) :
    ((M₁ / 2 : ℝ) : ℂ) * massPhase M₁ r + star ((M₁ / 2 : ℝ) : ℂ) * conj (massPhase M₁ r) = r := by
  have h0 : 0 ≤ M₁ := (abs_nonneg r).trans h
  have h1 : M₁ * Real.cos (Real.arccos (r / M₁)) = r := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using (abs_nonpos_iff.1 h).symm
    · obtain ⟨h2, h3⟩ := abs_le.1 h
      rw [Real.cos_arccos (by rw [le_div_iff₀ h0]; linarith) (by rw [div_le_iff₀ h0]; linarith)]
      field_simp
  rw [Complex.star_def, Complex.conj_ofReal, ← mul_add, Complex.add_conj, massPhase,
    Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_mul, Complex.ofReal_inj]
  linarith

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)

/-- The unitary operator of the phases of the mass at the vertex `v`. -/
def massEnd (M₁ : ℝ) (M : Vertex L → m → ℝ) (v : Vertex L) :
    Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  matterAlg (Link L) b bm v (diagonalEnd bm fun μ ↦ massPhase M₁ (M v μ))

/-- The adjoint of `massEnd`. -/
def massEndAdjoint (M₁ : ℝ) (M : Vertex L → m → ℝ) (v : Vertex L) :
    Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  matterAlg (Link L) b bm v (diagonalEnd bm fun μ ↦ conj (massPhase M₁ (M v μ)))

variable {b bm}

theorem hasDefect_massPhase {F : m → ℂ} (hF : ∀ μ, conj (F μ) * F μ = 1) :
    HasDefect bm (diagonalEnd bm F) (diagonalEnd bm fun μ ↦ conj (F μ)) := by
  classical
  refine hasDefect_of_mul_eq_one (isAdjoint_iff.2 fun k l ↦ ?_) ?_
  · rw [diagonalEnd_basis, diagonalEnd_basis, map_smul, map_smul, bm.repr_self, bm.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases h : k = l
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]
  · rw [diagonalEnd_mul_diagonalEnd]
    exact bm.ext fun μ ↦ by rw [diagonalEnd_basis, hF, one_smul]; rfl

/-- An operator that commutes with a diagonal operator commutes with its functions. -/
theorem commute_diagonalEnd_comp {N X : Type*} [AddCommGroup N] [Module ℂ N]
    {c : Module.Basis X ℂ N} {A : Module.End ℂ N} {r : X → ℝ}
    (h : Commute A (diagonalEnd c fun x ↦ (r x : ℂ))) (F : ℝ → ℂ) :
    Commute A (diagonalEnd c fun x ↦ F (r x)) := by
  refine c.ext fun x ↦ c.repr.injective (Finsupp.ext fun y ↦ ?_)
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul, Finsupp.smul_apply,
    repr_diagonalEnd_mul, smul_eq_mul]
  have h1 := congrArg (fun K : Module.End ℂ N ↦ c.repr (K (c x)) y) h.eq
  simp only [mul_apply_eq_comp, diagonalEnd_basis, map_smul, Finsupp.smul_apply,
    repr_diagonalEnd, smul_eq_mul] at h1
  by_cases h0 : c.repr (A (c x)) y = 0
  · rw [h0, mul_zero, mul_zero]
  · have h2 : r x = r y := by exact_mod_cast mul_right_cancel₀ h0 h1
    rw [h2]

/-- **The phases of the mass are terms at a single vertex.** -/
theorem isSiteTerm_massEnd (f : κ → ℕ) (M₁ : ℝ) (M : Vertex L → m → ℝ) (v : Vertex L) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) {.inr v} (massEnd b bm M₁ M v) (massEndAdjoint b bm M₁ M v)
      1 1 := by
  have h1 := hasDefect_massPhase (bm := bm) fun μ ↦ massPhase_mul_conj M₁ (M v μ)
  have h2 := hasDefect_massPhase (bm := bm) (F := fun μ ↦ conj (massPhase M₁ (M v μ))) fun μ ↦ by
    rw [mul_comm, Complex.conj_conj, massPhase_mul_conj]
  simp only [Complex.conj_conj] at h2
  have h3 := isAdjoint_matterAlg (b := b) (E := Link L) v h1.isAdjoint
  refine ⟨h3, zero_le_one, isL2Bounded_of_mem_isometrySubmonoid (h3.mem_isometrySubmonoid ?_),
    isProductSum_matterAlg v h1, isProductSum_matterAlg v h2,
    fun s ↦ (raisesBy_matterAlg v _ s).mono zero_le_one,
    fun s ↦ (raisesBy_matterAlg v _ s).mono zero_le_one⟩
  rw [← map_mul, diagonalEnd_mul_diagonalEnd]
  have h4 : (diagonalEnd bm fun μ ↦ conj (massPhase M₁ (M v μ)) * massPhase M₁ (M v μ)) = 1 :=
    bm.ext fun μ ↦ by rw [diagonalEnd_basis, massPhase_mul_conj, one_smul]; rfl
  rw [h4, map_one]

variable (b bm) in
/-- **The mass at a vertex** as a bounded operator. -/
def massTerm (M₁ : ℝ) (M : Vertex L → m → ℝ) (v : Vertex L) :
    ConfigL2 (Link L ⊕ Vertex L) (κ × m) →L[ℂ] ConfigL2 (Link L ⊕ Vertex L) (κ × m) :=
  hermitianTerm ((M₁ / 2 : ℝ) : ℂ) (massEnd b bm M₁ M v) (massEndAdjoint b bm M₁ M v)

/-- The mass at `v` multiplies by `M_v(μ)`, with `μ` the state of the matter at `v`. -/
theorem massTerm_apply {M₁ : ℝ} {M : Vertex L → m → ℝ} (hM : ∀ v μ, |M v μ| ≤ M₁) (v : Vertex L)
    (ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (k : Link L ⊕ Vertex L → κ × m) :
    massTerm b bm M₁ M v ψ k = (M v (k (.inr v)).2 : ℂ) * ψ k := by
  classical
  have h1 (F : m → ℂ) (k : Link L ⊕ Vertex L → κ × m) :
      matterAlg (Link L) b bm v (diagonalEnd bm F) (configBasisL2 (Link L ⊕ Vertex L) (κ × m) k) =
        F (k (.inr v)).2 • configBasisL2 (Link L ⊕ Vertex L) (κ × m) k := by
    refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).apply_of_eigen
      (A := (diagonalEnd bm F).lTensor (Space D)) (a := fun x ↦ F x.2) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, diagonalEnd_basis,
      TensorProduct.tmul_smul]
  have h2 : ((M₁ / 2 : ℝ) : ℂ) • massEnd b bm M₁ M v + star ((M₁ / 2 : ℝ) : ℂ) •
      massEndAdjoint b bm M₁ M v = diagonalEnd (configBasisL2 (Link L ⊕ Vertex L) (κ × m))
        fun k ↦ (M v (k (.inr v)).2 : ℂ) :=
    (configBasisL2 (Link L ⊕ Vertex L) (κ × m)).ext fun k ↦ by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, massEnd,
        massEndAdjoint, h1, h1, diagonalEnd_basis, smul_smul, smul_smul, ← add_smul,
        mul_massPhase_add (hM v _)]
  rw [massTerm, hermitianTerm, h2,
    extendL2_diagonalEnd_apply (C := M₁) ((abs_nonneg _).trans (hM v (k (.inr v)).2))]
  exact fun k ↦ by rw [Complex.norm_real]; exact hM v _

/-! ### The conditions on the Hamiltonian -/

/-- **The conditions on the couplings and on the matter**: bounds, unitary matter and a
gauge-invariant mass. -/
structure IsBoundedMatter (bm : Module.Basis m ℂ Mm)
    (matter : Vertex L → Matter D (Module.End ℂ Mm)) (a : Link L → ℝ) (β : Corner L → ℂ)
    (t : Link L → ℂ) (M : Vertex L → m → ℝ) (a₀ a₁ B M₁ : ℝ) : Prop where
  /-- The lower bound of the electric couplings. -/
  le_electric : ∀ e, a₀ ≤ a e
  /-- The upper bound of the electric couplings. -/
  electric_le : ∀ e, a e ≤ a₁
  /-- The magnetic couplings. -/
  plaquette_le : ∀ p, ‖β p‖ ≤ B
  /-- The hopping amplitudes. -/
  hopping_le : ∀ e, ‖t e‖ ≤ B
  /-- The bound of the mass. -/
  mass_le : ∀ x μ, |M x μ| ≤ M₁
  /-- The matter is unitary. -/
  unitary : ∀ x, IsUnitaryMatter bm (matter x)
  /-- The mass is gauge invariant. -/
  mass_invariant : ∀ x g, Commute ((matter x).charge g).val (diagonalEnd bm fun μ ↦ (M x μ : ℂ))

/-- **The energy of a configuration**: the electric energy of the links and the mass of the matter
at the vertices. -/
def physicalEnergy (ev : κ → ℝ) (a : Link L → ℝ) (M : Vertex L → m → ℝ)
    (k : Link L ⊕ Vertex L → κ × m) : ℝ :=
  ∑ e, a e * ev (k (.inl e)).1 + ∑ v, M v (k (.inr v)).2

/-! ### The geometry of the symmetry -/

theorem edist_symmetrySites_le (w : Vertex L ⊕ (Link L ⊕ Vertex L)) :
    ∀ s ∈ symmetrySites (squareLinks L) w, ∀ s' ∈ symmetrySites (squareLinks L) w,
      (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos s) (sitePos s') ≤
        (2 : ℕ) := by
  rcases w with v | s
  · have h1 : ∀ s ∈ gaussSites (squareLinks L) v,
        (planeDomainGraph (rectangularDomain (L + 1) (L + 1))).edist (sitePos (.inr v))
          (sitePos s) ≤ 1 := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact (SimpleGraph.edist_self).trans_le zero_le_one
      · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
        rcases (Finset.mem_filter.1 he).2 with h2 | h2
        · refine (le_of_eq ?_).trans zero_le_one
          rw [SimpleGraph.edist_eq_zero_iff]
          exact congrArg (rectangleSiteEquiv (L + 1) (L + 1)) h2.symm
        · have h3 := (SimpleGraph.edist_eq_one_iff_adj.2 (adj_src_dst e)).le
          rw [h2, SimpleGraph.edist_comm] at h3
          exact h3
    intro s hs s' hs'
    have h2 := h1 s hs
    rw [SimpleGraph.edist_comm] at h2
    exact SimpleGraph.edist_triangle.trans ((add_le_add h2 (h1 s' hs')).trans
      (by norm_num [one_add_one_eq_two]))
  · intro t ht t' ht'
    rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 ht', SimpleGraph.edist_self]
    exact zero_le

theorem card_filter_mem_symmetrySites_le (s : Link L ⊕ Vertex L) :
    (Finset.univ.filter fun w ↦ s ∈ symmetrySites (squareLinks L) w).card ≤ 3 := by
  classical
  have key : ∀ x y : Vertex L ⊕ (Link L ⊕ Vertex L), (∀ v, s ∈ gaussSites (squareLinks L) v →
      (.inl v : Vertex L ⊕ (Link L ⊕ Vertex L)) = x ∨ .inl v = y) →
        (Finset.univ.filter fun w ↦ s ∈ symmetrySites (squareLinks L) w).card ≤ 3 := by
    intro x y h
    refine (Finset.card_le_card (t := {x, y, .inr s}) fun w hw ↦ ?_).trans Finset.card_le_three
    have h1 := (Finset.mem_filter.1 hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases w with v | s'
    · exact (h v h1).imp_right .inl
    · exact .inr (.inr (by rw [Finset.mem_singleton.1 h1]))
  rcases s with e | v'
  · refine key (.inl ((squareLinks L).src e)) (.inl ((squareLinks L).dst e)) fun v hv ↦ ?_
    rcases Finset.mem_insert.1 hv with h0 | hv
    · exact (Sum.inl_ne_inr h0).elim
    · obtain ⟨e', he', h0⟩ := Finset.mem_map.1 hv
      obtain rfl := Sum.inl_injective h0
      exact (Finset.mem_filter.1 he').2.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]
  · refine key (.inl v') (.inl v') fun v hv ↦ ?_
    rcases Finset.mem_insert.1 hv with h0 | hv
    · exact .inl (by rw [Sum.inr_injective h0])
    · obtain ⟨e', -, h0⟩ := Finset.mem_map.1 hv
      exact (Sum.inl_ne_inr h0).elim

/-! ### The theorem -/

variable {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
  {t : Link L → ℂ} {M : Vertex L → m → ℝ} {a₀ a₁ B M₁ : ℝ}

/-- **Gauge-invariant close terms**: terms made of operators on few sites that are close to each
other (`LGT.YangMills.MatterSites.IsCloseTerms`), commute with the gauge transformations, and do not
act on the idle factors. -/
structure IsGaugeCloseTerms (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (matter : Vertex L → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) {P : Type*} [Fintype P]
    (f : κ → ℕ) (S : P → Finset (Link L ⊕ Vertex L))
    (X X' : P → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)) (N N' k d R : ℕ) : Prop
    extends IsCloseTerms f S X X' N N' k d R where
  /-- The terms are gauge invariant. -/
  gauge : ∀ g p, conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (X p) = X p ∧
    conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (X' p) = X' p
  /-- The terms do not act on the idle factors. -/
  idle : ∀ s p, Commute (idleSign b bm o μ₀ s) (X p) ∧ Commute (idleSign b bm o μ₀ s) (X' p)

/-- The plaquettes and the hopping terms are gauge-invariant close terms. -/
theorem isGaugeCloseTerms_termEnd (hM : ∀ v, IsUnitaryMatter bm (matter v)) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (o : κ) (μ₀ : m) :
    IsGaugeCloseTerms b bm matter o μ₀ f termSites (termEnd b bm matter)
      (termEndAdjoint b bm matter) (Fintype.card n) (termProducts (Fintype.card n)) 4 4 2 where
  toIsCloseTerms := isCloseTerms_termEnd hf hM
  gauge := conj_gauge_termEnd
  idle := commute_idleSign_termEnd o μ₀

variable {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
  {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)} {N N' k d R : ℕ}

/-- Close terms remain close if the masses are added. -/
theorem IsCloseTerms.add_mass (M₁ : ℝ) (M : Vertex L → m → ℝ) {f : κ → ℕ}
    (hX : IsCloseTerms f S X X' N N' k d R) :
    IsCloseTerms f (Sum.elim S fun v ↦ {.inr v}) (Sum.elim X (massEnd b bm M₁ M))
      (Sum.elim X' (massEndAdjoint b bm M₁ M)) (max N 1) (max N' 1) (max k 1) (d + 1) R where
  isSiteTerm := by
    rintro (p | v)
    · exact (hX.isSiteTerm p).mono (by exact_mod_cast le_max_left _ _) (le_max_left _ _)
    · exact (isSiteTerm_massEnd f M₁ M v).mono (by exact_mod_cast le_max_right _ _)
        (le_max_right _ _)
  card_le := by
    rintro (p | v)
    · exact (hX.card_le p).trans (le_max_left _ _)
    · exact (Finset.card_singleton _).trans_le (le_max_right _ _)
  degree_le s := by
    classical
    have h1 : (Finset.univ.filter fun v : Vertex L ↦ s ∈ ({.inr v} : Finset _)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv v' hv' ↦ ?_
      have h2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv).2
      have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv').2
      exact Sum.inr_injective (h2.symm.trans h3)
    refine (Finset.card_le_card (t := (Finset.univ.filter fun p ↦ s ∈ S p).disjSum
      (Finset.univ.filter fun v : Vertex L ↦ s ∈ ({.inr v} : Finset _))) ?_).trans ?_
    · rintro (p | v) hp
      · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
    · rw [Finset.card_disjSum]
      exact add_le_add (hX.degree_le s) h1
  edist_le := by
    rintro (p | v)
    · exact hX.edist_le p
    · intro s hs s' hs'
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs', SimpleGraph.edist_self]
      exact zero_le

/-- The masses commute with the gauge transformations. -/
theorem IsBoundedMatter.conj_gauge_massEnd (h : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁)
    (g : Vertex L → G) (v : Vertex L) :
    conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g) (massEnd b bm M₁ M v) =
        massEnd b bm M₁ M v ∧
      conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
        (massEndAdjoint b bm M₁ M v) = massEndAdjoint b bm M₁ M v := by
  have key (F : ℝ → ℂ) : conjAlgEquiv ℂ ((siteSystem b bm (squareLinks L) matter).gauge g)
      (matterAlg (Link L) b bm v (diagonalEnd bm fun μ ↦ F (M v μ))) =
        matterAlg (Link L) b bm v (diagonalEnd bm fun μ ↦ F (M v μ)) := by
    refine (GaugeSystem.conj_gauge_matterEmb _ g v _).trans ?_
    exact congrArg _ (conjAlgEquiv_apply_of_commute
      (commute_diagonalEnd_comp (h.mass_invariant v (g v)) F))
  exact ⟨key _, key fun r ↦ conj (massPhase M₁ r)⟩

variable (b bm X X' β t M M₁) in
/-- All bounded terms: the terms `β_p X_p + h.c.`, `t_e X_e + h.c.` and the masses. -/
def boundedTerm (p : (Corner L ⊕ Link L) ⊕ Vertex L) :
    ConfigL2 (Link L ⊕ Vertex L) (κ × m) →L[ℂ] ConfigL2 (Link L ⊕ Vertex L) (κ × m) :=
  hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p)
    (Sum.elim X (massEnd b bm M₁ M) p) (Sum.elim X' (massEndAdjoint b bm M₁ M) p)

theorem sum_boundedTerm : ∑ p, boundedTerm b bm β t M M₁ X X' p =
    ∑ p, couplingTerm X X' β t p + ∑ v, massTerm b bm M₁ M v :=
  Fintype.sum_sum_type _

theorem IsBoundedMatter.norm_coupling_le [Nonempty m]
    (h : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁) (p : (Corner L ⊕ Link L) ⊕ Vertex L) :
    ‖Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p‖ ≤ max B M₁ := by
  rcases p with (p | e) | v
  · exact (h.plaquette_le p).trans (le_max_left _ _)
  · exact (h.hopping_le e).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (h.mass_le v (Classical.arbitrary m))
    change ‖((M₁ / 2 : ℝ) : ℂ)‖ ≤ M₁
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

variable {ev : κ → ℝ} {o : κ} {μ₀ : m}

/-- **The gauge transformations and the signs of the idle factors** are a family of symmetries of
the Hamiltonian, for energies that the translations of a link preserve. -/
theorem IsBoundedMatter.isUnitaryProductFamily_of_translate
    (h : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {f : κ → ℕ}
    (hX : IsGaugeCloseTerms b bm matter o μ₀ f S X X' N N' k d R)
    (hfev : ∀ x y, ev x = ev y → f x = f y) {𝔅 : PlanarBounds} (hR : 2 ≤ 𝔅.R) (hn : 3 ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 sitePos (boundedTerm b bm β t M M₁ X X')
      (fun x : κ × m ↦ f x.1) (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
      (symmetryFamily b bm (squareLinks L) matter o μ₀) (symmetrySites (squareLinks L)) := by
  have hX₁ := hX.toIsCloseTerms.add_mass (b := b) (bm := bm) M₁ M
  refine MatterSites.isUnitaryProductFamily_of_translate hl hr h.unitary hev (fun x y ↦ hfev _ _)
    (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ ?_) (fun s p ↦ ?_)
    (fun w s hs s' hs' ↦ (edist_symmetrySites_le w s hs s' hs').trans (by exact_mod_cast hR))
    fun s ↦ (card_filter_mem_symmetrySites_le s).trans hn
  · refine commute_gaugeL2_hermitianTerm hl hr h.unitary (hX₁.isSiteTerm p) _ g ?_ ?_
    · rcases p with p | v
      exacts [(hX.gauge g p).1, (h.conj_gauge_massEnd g v).1]
    · rcases p with p | v
      exacts [(hX.gauge g p).2, (h.conj_gauge_massEnd g v).2]
  · obtain ⟨h6, h7⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
    refine commute_extendL2_hermitianTerm (hX₁.isSiteTerm p)
      (isL2Bounded_of_mem_isometrySubmonoid (h6.mem_isometrySubmonoid h7)) ?_ ?_ _
    · rcases p with p | v
      exacts [(hX.idle s p).1, (commute_idleSign o μ₀ s).2 v _]
    · rcases p with p | v
      exacts [(hX.idle s p).2, (commute_idleSign o μ₀ s).2 v _]

/-- **The gauge transformations and the signs of the idle factors** are a family of symmetries of
the Hamiltonian. -/
theorem IsBoundedMatter.isUnitaryProductFamily (h : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : κ → ℕ}
    (hX : IsGaugeCloseTerms b bm matter o μ₀ f S X X' N N' k d R)
    (hfev : ∀ x y, ev x = ev y → f x = f y) {𝔅 : PlanarBounds} (hR : 2 ≤ 𝔅.R) (hn : 3 ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 sitePos (boundedTerm b bm β t M M₁ X X')
      (fun x : κ × m ↦ f x.1) (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
      (symmetryFamily b bm (squareLinks L) matter o μ₀) (symmetrySites (squareLinks L)) :=
  h.isUnitaryProductFamily_of_translate hl hr (eq_of_translate_ne_zero hT hev) hX hfev hR hn

/-- The idle factors of the vertices in a physical state. -/
theorem fst_eq_of_mem_physicalSubspace {ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm (squareLinks L) matter o μ₀) {k : Link L ⊕ Vertex L → κ × m}
    (hk : ψ k ≠ 0) (v : Vertex L) : (k (.inr v)).1 = o := by
  by_contra h0
  refine hk (hψ.2 k (.inr v) ?_)
  simp only [idleValue, Sum.elim_inr, ite_eq_right h0]
  norm_num

/-- **The ground state for the Hamiltonian with idle factors.** The mass is a part of the bounded
terms, and the idle factors have an energy that vanishes on the physical states. -/
theorem IsBoundedMatter.isGappedGroundStateOn (h : IsBoundedMatter bm matter a β t M a₀ a₁ B M₁)
    (hev0 : ev o = 0) {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
      (physicalEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
        (∑ p, boundedTerm b bm β t M M₁ X X' p) Ω E₀ Δ := by
  rw [sum_boundedTerm]
  refine hΩ.of_diagonal (g := fun k ↦ ∑ v, M v (k (.inr v)).2) (fun ψ k ↦ ?_) fun ψ hψ k hk ↦ ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ massTerm_apply h.mass_le v ψ k
  · rw [Fintype.sum_sum_type, physicalEnergy]
    have h1 : ∑ v, (electricWeight a a₀ (.inr v) * ev (k (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace hψ hk v, hev0, mul_zero, add_zero]
    rw [h1]
    simp [electricWeight]

/-- **A gap on the physical states is a gap on the invariant functions of a planar Hamiltonian.**
There is a height of the states of a link, given by `C > 0`, with the following property. For all
numbers `N'`, `k`, `d ≥ 2` and `R ≥ 2`, all bounds `0 < a₀ ≤ a₁`, `B`, `M₁` and every `ε` there are
bounds `𝔅` of range `R` and a height `m₀` as follows. Let the couplings and the matter satisfy the
bounds (`LGT.YangMills.MatterSites.IsBoundedMatter`), let the terms be gauge invariant and close
(`LGT.YangMills.MatterSites.IsGaugeCloseTerms`), and let `Ω` be a normalized eigenvector in the
space of the physical states, with a gap `Δ` on the physical states and with `P(ev(k_e) > ε) ≤ 1/4`
for every link. Then the Hamiltonian is planar with the bounds `𝔅`, the gauge transformations and
the signs of the idle factors are a planar symmetry, `Ω` has the gap `Δ` on the invariant functions,
and the height of every site is larger than `m₀` with probability at most `1/4`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_planar_of_physical_gap [Finite m]
    [DecidableEq κ] [DecidableEq m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C : ℝ, 0 < C ∧ IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
      ∀ (N' k d R : ℕ), 2 ≤ d → 2 ≤ R → ∀ {a₀ a₁ B M₁ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ε : ℝ,
      ∃ (𝔅 : PlanarBounds) (m₀ : ℕ), 𝔅.R = R ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
      {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}
      {E₀ Δ : ℝ}, IsBoundedMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGaugeCloseTerms b bm matter o μ₀ (fun k ↦ casimirHeight C (ev k)) S X X' (Fintype.card n)
        N' k d R →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (physicalEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      IsPlanarHamiltonian 𝔅 sitePos (boundedTerm b bm β t M M₁ X X')
          (Sum.elim S fun v ↦ {.inr v}) (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0) (o, μ₀) ∧
        (∀ p, HasSiteProducts (Sum.elim S (fun v ↦ {.inr v}) p)
          (boundedTerm b bm β t M M₁ X X' p) (max B M₁) (2 * max N' 1)) ∧
        IsPlanarSymmetry 𝔅 sitePos (boundedTerm b bm β t M M₁ X X')
          (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
          (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm (squareLinks L) matter o μ₀))
          (symmetrySites (squareLinks L)) ∧
        IsGappedGroundStateOn (invariantSubspace (fun x : κ × m ↦ casimirHeight C (ev x.1))
            (factorMatrices (b.tensorProduct bm)
              (symmetryFamily b bm (squareLinks L) matter o μ₀)))
          (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
          (∑ p, boundedTerm b bm β t M M₁ X X' p) Ω E₀ Δ ∧
        ∀ s, ‖cut {k : Link L ⊕ Vertex L → κ × m | m₀ < casimirHeight C (ev (k s).1)} Ω‖ ^ 2 ≤
          1 / 4 := by
  classical
  have _ := Fintype.ofFinite m
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  refine ⟨C₁, hC₁, hf, fun N' k d R hd hR {a₀ a₁ B M₁} ha₀ ha₁ hB ε ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hB' : 0 ≤ max B M₁ := hB.trans (le_max_left _ _)
  refine ⟨matterBounds (max (Fintype.card n) 1) (Fintype.card m) (d + 1) R hC₁ ha₀ ha₁ hB'
    (M₁ := 0) le_rfl Z, casimirHeight C₁ ε, rfl,
    fun {L matter a β t M S X X' Ω E₀ Δ} h hX₀ hΩ hε ↦ ?_⟩
  have _ : Nonempty m := ⟨μ₀⟩
  have hX := hX₀.toIsCloseTerms.add_mass (b := b) (bm := bm) M₁ M
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP := isPlanarHamiltonian_of_isCloseTerms (μ₀ := μ₀) (w := electricWeight a a₀)
    (r := fun _ _ ↦ 0) (by
      rintro (e | x)
      exacts [⟨h.le_electric e, h.electric_le e⟩, ⟨le_rfl, ha₁⟩])
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ rfl) h.norm_coupling_le hev hb.ev_vacuum hC₁ ha₀ ha₁ hB'
    le_rfl hX hZ'
  have hfam := h.isUnitaryProductFamily (o := o) (μ₀ := μ₀) hl hr hT hb.casimir_eq hX₀
    (fun x y hxy ↦ by simp only [hxy])
    (𝔅 := matterBounds (max (Fintype.card n) 1) (Fintype.card m) (d + 1) R hC₁ ha₀ ha₁ hB'
      (M₁ := 0) le_rfl Z) hR (by simp only [matterBounds]; omega)
  have hK : invariantSubspace (fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
      (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm (squareLinks L) matter o μ₀)) =
        physicalSubspace b bm (squareLinks L) matter o μ₀ :=
    SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans
      (mem_physicalSubspace_iff hl hr h.unitary o μ₀).symm
  have hΩ' := h.isGappedGroundStateOn hb.ev_vacuum hΩ
  rw [← hK] at hΩ'
  refine ⟨hP, fun p ↦ ?_, hfam.isPlanarSymmetry hP, hΩ', fun s ↦ ?_⟩
  · exact ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h.norm_coupling_le p) le_rfl
  · have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
      by_contra h0
      refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
      exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
    rcases s with e | v
    · exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_cut_le_of_subset (fun k hk ↦ hmon hk) Ω) 2).trans (hε e)
    · have h1 : cut {k : Link L ⊕ Vertex L → κ × m |
          casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)} Ω = 0 := by
        refine lp.ext (funext fun k ↦ ?_)
        by_cases hk : casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)
        · rw [cut_apply_of_mem hk]
          by_contra h0
          rw [fst_eq_of_mem_physicalSubspace hΩ.mem h0 v, hb.ev_vacuum] at hk
          simp [casimirHeight] at hk
        · rw [cut_apply_of_notMem hk]
          rfl
      rw [h1]
      norm_num

/-- **The area law for gauge-invariant close terms, from a gap on the gauge-invariant states.** This
is `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap` for any terms that are
gauge invariant and close (`LGT.YangMills.MatterSites.IsGaugeCloseTerms`), with a height of the
states of a link that does not depend on the bounds. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_closeTerms_of_physical_gap
    [Finite m] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ IsUnitaryLink b (fun k ↦ casimirHeight C₁ (ev k)) (linkU D) (linkUrev D) ∧
      ∀ (N' k d R : ℕ), 2 ≤ d → 2 ≤ R →
      ∀ {a₀ a₁ B M₁ Δ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → 0 < Δ → ∀ ε : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → m → ℝ} {S : Corner L ⊕ Link L → Finset (Link L ⊕ Vertex L)}
      {X X' : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      IsBoundedMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGaugeCloseTerms b bm matter o μ₀ (fun k ↦ casimirHeight C₁ (ev k)) S X X' (Fintype.card n)
        N' k d R →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (physicalEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
        ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  obtain ⟨C₁, hC₁, hf, H₁⟩ := hb.exists_planar_of_physical_gap hT hTh bm μ₀
  refine ⟨C₁, hC₁, hf, fun N' k d R hd hR {a₀ a₁ B M₁ Δ} ha₀ ha₁ hB hΔ ε ↦ ?_⟩
  obtain ⟨𝔅, m₀, -, H₁⟩ := H₁ N' k d R hd hR (M₁ := M₁) ha₀ ha₁ hB ε
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁) (2 * max N' 1) hΔ m₀
  refine ⟨C, hC, fun {L matter a β t M S X X' Ω E₀} h hX hΩ hε A ↦ ?_⟩
  obtain ⟨hP, hprod, hU, hΩ', h0⟩ := H₁ h hX hΩ hε
  exact H (preconnected_rectangularDomain (L + 1)) hP hprod hU hΩ' h0 A

/-- **The area law for a compact gauge group with matter, from a gap on the gauge-invariant
states.** Let `b` be an eigenbasis of the electric energy of a link of a compact matrix group. For
all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the
following property. Let `L` be any size, let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterSites.IsBoundedMatter`), and let `Ω` be a normalized eigenvector of the
Hamiltonian in the space of the physical states, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`: its electric energy is at most `ε` with probability at
  least `3/4`. A mean energy of at most `ε / 4` is sufficient
  (`LGT.LocalCutoff.norm_cut_sq_le_of_mean_energy`).

Then for every set `A` of vertices the entropy of `Ω` on the matter at the vertices in `A` and the
links that begin there is at most `C |∂A|`.

The couplings are arbitrary within the bounds. **Both properties of `Ω` are hypotheses**, and the
second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_matter_of_physical_gap [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ}
      {Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E₀ : ℝ},
      IsBoundedMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (physicalEnergy ev a M) (∑ p, matterTerm b bm matter β t p) Ω E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
        ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C₁, -, hf, H⟩ := hb.exists_configEntropy_le_closeTerms_of_physical_gap hT hTh bm μ₀
  obtain ⟨C, hC, H⟩ := H (termProducts (Fintype.card n)) 4 4 2 (by norm_num) le_rfl (M₁ := M₁) ha₀
    ha₁ hB hΔ ε
  exact ⟨C, hC, fun h hΩ hε A ↦ H h (isGaugeCloseTerms_termEnd h.unitary hf o μ₀) hΩ hε A⟩

end MatterSites

end YangMills

end LGT

end
