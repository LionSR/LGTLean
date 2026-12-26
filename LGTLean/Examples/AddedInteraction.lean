/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AddedFermionTerms
import LGTLean.Models.YangMills.MatterSitesGauss
import LGTLean.Reduction.LocalTruncation
import LGTLean.Reduction.PositiveEnergy

/-!
# Additional terms with constants on the states of large electric energy

`LGT.YangMills.MatterLattice.IsAddedInteraction` is an additional interaction whose terms are equal
to constants on the states in which a link of their region has a large electric energy. The
conditions do not mention positions in the plane. On the physical states it is the sum of these
constants and of an additional interaction with a cutoff
(`LGT.YangMills.MatterLattice.IsAddedInteraction.exists_cut`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

/-! ### Restrictions of an operator -/

section Cut

variable {X : Type*} {B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {A : Set X}

/-- The matrix elements of the restriction of an operator to a set of configurations. -/
theorem cut_mul_mul_cut_apply_of_mem {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    (cut A * B * cut A) (ketL2 y) x = B (ketL2 y) x := by
  have h1 : cut A (ketL2 y) = ketL2 y := by
    classical
    refine lp.ext (funext fun z ↦ ?_)
    by_cases hz : z ∈ A
    · rw [cut_apply_of_mem hz]
    · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right (by rintro rfl; exact hz hy)]
  change cut A (B (cut A (ketL2 y))) x = _
  rw [cut_apply_of_mem hx, h1]

theorem mem_of_cut_mul_mul_cut_ne_zero {x y : X} (h : (cut A * B * cut A) (ketL2 y) x ≠ 0) :
    x ∈ A ∧ y ∈ A := by
  classical
  constructor <;> by_contra h0 <;> refine h ?_
  · exact cut_apply_of_notMem h0 _
  · have h1 : cut A (ketL2 y) = 0 := by
      refine lp.ext (funext fun z ↦ ?_)
      by_cases hz : z ∈ A
      · rw [cut_apply_of_mem hz, ketL2_apply, ite_eq_right (by rintro rfl; exact h0 hz)]
        rfl
      · rw [cut_apply_of_notMem hz]
        rfl
    change cut A (B (cut A (ketL2 y))) x = 0
    rw [h1, map_zero, map_zero]
    rfl

/-- An operator that does not connect a set of configurations with its complement commutes with the
restriction to the set. -/
theorem commute_cut_of_forall (h : ∀ x y, B (ketL2 y) x ≠ 0 → (x ∈ A ↔ y ∈ A)) :
    Commute B (cut A) := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : (cut A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ketL2 y) =
      (if y ∈ A then 1 else 0 : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z ∈ A
    · rw [cut_apply_of_mem hz, ketL2_apply]
      split_ifs with h2 h3 h3 <;> simp_all
    · rw [cut_apply_of_notMem hz]
      split_ifs with h2 h3 h3 <;> simp_all
  change B (cut A (ketL2 y)) x = cut A (B (ketL2 y)) x
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : B (ketL2 y) x = 0
  · rw [h0, mul_zero]
    by_cases hx : x ∈ A
    · rw [cut_apply_of_mem hx, h0]
    · rw [cut_apply_of_notMem hx]
  · by_cases hx : x ∈ A
    · rw [cut_apply_of_mem hx, ite_eq_left ((h x y h0).1 hx), one_mul]
    · rw [cut_apply_of_notMem hx, ite_eq_right (mt (h x y h0).2 hx), zero_mul]

/-- **A constant on the subspace changes the energy of the ground state only.** -/
theorem _root_.LGT.FluxTail.IsGappedGroundStateOn.sub_const {K : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
    {T T' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ c : ℝ}
    (h : IsGappedGroundStateOn K d T Ω E₀ Δ) (hT : ∀ ψ ∈ K, T ψ = T' ψ + (c : ℂ) • ψ) :
    IsGappedGroundStateOn K d T' Ω (E₀ - c) Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    have h1 := h.eigen x
    rw [hT Ω h.mem, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    push_cast
    linear_combination h1
  gap y hy hs hΩ := by
    have h1 := h.gap y hy hs hΩ
    rw [hT y hy, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((c : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2).re = c * ‖y‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.add_re] at h1
    change _ ≤ _ + (_ + ((c : ℂ) * ((‖y‖ : ℝ) : ℂ) ^ 2).re) at h1
    rw [h2] at h1
    linarith

end Cut

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*}
  [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

/-- The vertex of a site: the vertex itself, or the vertex where the link begins. -/
def siteVertex (Λ : Lattice V E) : E ⊕ V → V := Sum.elim Λ.src id

/-- **An additional interaction**: self-adjoint gauge-invariant operators `h_i` of norm at most `J`
in the regions `S_i` of a net `𝔄` of operators on the links and vertices. A region has at most `N`
sites, paths of at most `R` links connect them, and a site belongs to at most `n₁` regions. Up to a
constant `c_i` with `|c_i| ≤ J`, a term connects only configurations in which the links of its
region have electric energies of at most `ε₁`. -/
structure IsAddedInteraction (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) (ev : κ → ℝ)
    (𝔄 : LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)))
    {I : Type*} [Fintype I] (h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))
    (c : I → ℝ) (S : I → Finset (E ⊕ V)) (J ε₁ : ℝ) (N n₁ R : ℕ) : Prop where
  /-- The term is an operator of its region. -/
  mem : ∀ i, h i ∈ 𝔄.region (S i)
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ i, IsSelfAdjoint (h i)
  /-- The norm of a term. -/
  norm_le : ∀ i, ‖h i‖ ≤ J
  /-- The terms are gauge invariant. -/
  physical : ∀ i, IsPhysicalOperator b bm Λ matter o μ₀ (h i)
  /-- The number of sites of a region. -/
  card_le : ∀ i, (S i).card ≤ N
  /-- The number of regions that contain a site. -/
  card_filter_le : ∀ s, (Finset.univ.filter fun i ↦ s ∈ S i).card ≤ n₁
  /-- The sites of a region are close to each other. -/
  exists_path : ∀ i, ∀ s ∈ S i, ∀ s' ∈ S i,
    ∃ p : Λ.Path (siteVertex Λ s) (siteVertex Λ s'), p.length ≤ R
  /-- The constants. -/
  constant_le : ∀ i, |c i| ≤ J
  /-- The electric energies of the configurations that a term connects, up to the constant. -/
  energy_le : ∀ i x y, (h i - (c i : ℂ) • 1) (ketL2 y) x ≠ 0 →
    ∀ e, .inl e ∈ S i → ev (x (.inl e)).1 ≤ ε₁ ∧ ev (y (.inl e)).1 ≤ ε₁

omit [DecidableEq V] [DecidableEq E] in
/-- The positions of the ends of a path of `R` links are within distance `R`. -/
theorem IsPlacement.edist_le_of_path {Λ : Lattice V E} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
    {b₀ : ℕ} (h : IsPlacement Λ pos b₀) {v w : V} (p : Λ.Path v w) :
    (planeDomainGraph Λ').edist (pos (.inr v)) (pos (.inr w)) ≤ p.length := by
  have h1 : ∀ e, (planeDomainGraph Λ').edist (pos (.inr (Λ.dst e))) (pos (.inr (Λ.src e))) ≤ 1 :=
    fun e ↦ by rw [← h.pos_link]; exact h.edist_dst_le e
  induction p with
  | nil v => rw [SimpleGraph.edist_self]; exact zero_le
  | forward e p ih =>
    have h2 := h1 e
    rw [SimpleGraph.edist_comm] at h2
    refine SimpleGraph.edist_triangle.trans ((add_le_add h2 ih).trans ?_)
    rw [Lattice.Path.length, add_comm]; exact_mod_cast le_rfl
  | backward e p ih =>
    refine SimpleGraph.edist_triangle.trans ((add_le_add (h1 e) ih).trans ?_)
    rw [Lattice.Path.length, add_comm]; exact_mod_cast le_rfl

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {o : κ}
  {μ₀ : m} {ev : κ → ℝ} {I : Type*} [Fintype I]
  {h : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {c : I → ℝ}
  {S : I → Finset (E ⊕ V)} {J ε₁ : ℝ} {N n₁ R : ℕ} {r : V ↪ ℕ}

/-- **The additional interaction with a cutoff**: on the physical states the terms are constants and
terms that act between configurations of bounded electric energy. -/
theorem IsAddedInteraction.exists_cut
    (H : IsAddedInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r) h c S J ε₁ N n₁ R)
    {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ : ℕ} (hΛ : IsPlacement Λ pos b₀) (hev0 : ev o = 0)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hF : IsFermionMatter bm matter τ q) :
    ∃ h' : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m),
      IsCutInteraction b bm Λ matter o μ₀ ev (evenNet κ q μ₀ r) pos h' S (2 * J) (max ε₁ 0) N n₁
        R ∧
      ∀ (K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))), K ≤ physicalSubspace b bm Λ matter o μ₀ →
        ∀ {d : (E ⊕ V → κ × m) → ℝ} {T : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
          {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ},
        IsGappedGroundStateOn K d (T + ∑ i, h i) Ω E₀ Δ →
          IsGappedGroundStateOn K d (T + ∑ i, h' i) Ω (E₀ - ∑ i, c i) Δ := by
  classical
  let A : I → Set (E ⊕ V → κ × m) := fun i ↦ {k | ∀ v, .inr v ∈ S i → (k (.inr v)).1 = o}
  let B : I → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) := fun i ↦
    h i - (c i : ℂ) • 1
  have hsite : ∀ s s' : E ⊕ V, pos s = pos (.inr (siteVertex Λ s)) := fun s _ ↦ by
    rcases s with e | v
    exacts [hΛ.pos_link e, rfl]
  have hBm : ∀ i, B i ∈ (evenNet κ q μ₀ r).region (S i) := fun i ↦
    Subalgebra.sub_mem _ (H.mem i) (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  have hBs : ∀ i, IsSelfAdjoint (B i) := fun i ↦
    (H.isSelfAdjoint i).sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _))
  have hBn : ∀ i, ‖B i‖ ≤ 2 * J := fun i ↦ by
    refine (norm_sub_le _ _).trans ((add_le_add (H.norm_le i) ?_).trans (two_mul J).ge)
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (norm_nonneg _)).trans ?_)
    rw [mul_one, Complex.norm_real]
    exact H.constant_le i
  -- the sets are given by the idle factors
  have hidle : ∀ {k k' : E ⊕ V → κ × m} (v : V),
      idleValue o μ₀ (.inr v : E ⊕ V) k = idleValue o μ₀ (.inr v) k' →
        ((k (.inr v)).1 = o ↔ (k' (.inr v)).1 = o) := by
    intro k k' v hv
    have h2 : (1 : ℂ) ≠ -1 := by norm_num
    simp only [idleValue, Sum.elim_inr] at hv
    by_cases h3 : (k (.inr v)).1 = o <;> by_cases h4 : (k' (.inr v)).1 = o <;>
      simp [h3, h4, h2, h2.symm] at hv ⊢
  have hA : ∀ {k k' : E ⊕ V → κ × m} (i : I),
      (∀ s, idleValue o μ₀ s k = idleValue o μ₀ s k') → (k ∈ A i ↔ k' ∈ A i) := fun i hk ↦
    forall_congr' fun v ↦ imp_congr_right fun _ ↦ hidle v (hk _)
  have hAS : ∀ {k k' : E ⊕ V → κ × m} (i : I), (∀ s ∈ S i, k s = k' s) → (k ∈ A i ↔ k' ∈ A i) :=
    fun i hk ↦ forall_congr' fun v ↦ imp_congr_right fun hv ↦ by rw [hk _ hv]
  have hBp : ∀ i, IsPhysicalOperator b bm Λ matter o μ₀ (B i) := fun i ↦
    { gauge := fun g ↦ ((H.physical i).gauge g).sub_right ((Commute.one_right _).smul_right _)
      idle := fun s ↦ ((H.physical i).idle s).sub_right ((Commute.one_right _).smul_right _) }
  refine ⟨fun i ↦ cut (A i) * B i * cut (A i), ?_, fun K hK d T Ω E₀ Δ hΩ ↦ ?_⟩
  · exact
    { mem := fun i ↦ by
        have h1 := mem_fermionRegion_iff.1 (hBm i)
        refine mem_fermionRegion_iff.2 ⟨⟨fun x y hxy ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩,
          fun x y hxy ↦ ?_⟩
        · by_contra h0
          have h2 := mem_of_cut_mul_mul_cut_ne_zero h0
          exact h0 ((cut_mul_mul_cut_apply_of_mem h2.1 h2.2).trans (h1.1.1 x y hxy))
        · by_cases h2 : x ∈ A i ∧ y ∈ A i
          · rw [cut_mul_mul_cut_apply_of_mem h2.1 h2.2, cut_mul_mul_cut_apply_of_mem
              ((hAS i hx).1 h2.1) ((hAS i hy).1 h2.2)]
            exact h1.1.2 x y x' y' hx hy hxy hxy'
          · rw [not_not.1 (mt mem_of_cut_mul_mul_cut_ne_zero h2),
              not_not.1 (mt (mem_of_cut_mul_mul_cut_ne_zero (x := x') (y := y')) fun h3 ↦
                h2 ⟨(hAS i hx).2 h3.1, (hAS i hy).2 h3.2⟩), mul_zero, mul_zero]
        · have h2 := mem_of_cut_mul_mul_cut_ne_zero hxy
          rw [cut_mul_mul_cut_apply_of_mem h2.1 h2.2] at hxy
          exact h1.2 x y hxy
      isSelfAdjoint := fun i ↦ isSelfAdjoint_cut_mul_mul_cut (hBs i) _
      norm_le := fun i ↦ by
        refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_cut_le_one _)
          (norm_nonneg _) (by positivity)).trans ?_)
        rw [mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le_one _)).trans (hBn i)
      physical := fun i ↦
        { gauge := fun g ↦ by
            have h1 : Commute (MatterSites.gaugeL2 b bm Λ matter g) (cut (A i)) :=
              commute_cut_of_forall fun x y hxy ↦ hA i fun s ↦
                idleValue_eq_of_gaugeL2_ne_zero hl hr hF.unitary o μ₀ g hxy s
            exact (h1.mul_right ((hBp i).gauge g)).mul_right h1
          idle := fun s ↦ by
            have h1 : Commute (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s))
                (cut (A i)) := commute_cut_of_forall fun x y hxy ↦ by
              rw [extendL2_idleSign_apply] at hxy
              have h1 : x = y := by
                by_contra h0
                refine right_ne_zero_of_mul hxy ?_
                rw [ketL2_apply]
                exact ite_eq_right h0
              rw [h1]
            exact (h1.mul_right ((hBp i).idle s)).mul_right h1 }
      card_le := H.card_le
      card_filter_le := H.card_filter_le
      edist_le := fun i s hs s' hs' ↦ by
        obtain ⟨p, hp⟩ := H.exists_path i s hs s' hs'
        rw [hsite s s, hsite s' s]
        exact (hΛ.edist_le_of_path p).trans (by exact_mod_cast hp)
      energy_le := fun i x y hxy s hs ↦ by
        have h2 := mem_of_cut_mul_mul_cut_ne_zero hxy
        rw [cut_mul_mul_cut_apply_of_mem h2.1 h2.2] at hxy
        rcases s with e | v
        · have h3 := H.energy_le i x y hxy e hs
          exact ⟨h3.1.trans (le_max_left _ _), h3.2.trans (le_max_left _ _)⟩
        · rw [h2.1 v hs, h2.2 v hs, hev0]
          exact ⟨le_max_right _ _, le_max_right _ _⟩ }
  · have hfix : ∀ i, ∀ ψ ∈ physicalSubspace b bm Λ matter o μ₀, cut (A i) ψ = ψ := fun i ψ hψ ↦ by
      refine lp.ext (funext fun k ↦ ?_)
      by_cases hk : k ∈ A i
      · rw [cut_apply_of_mem hk]
      · rw [cut_apply_of_notMem hk]
        by_contra h0
        exact hk fun v _ ↦ fst_eq_of_mem_physicalSubspace hψ (Ne.symm h0) v
    refine hΩ.sub_const (c := ∑ i, c i) fun ψ hψ ↦ ?_
    have hψ := hK hψ
    have h1 : ∀ i, h i ψ = (cut (A i) * B i * cut (A i)) ψ + (c i : ℂ) • ψ := fun i ↦ by
      change _ = cut (A i) (B i (cut (A i) ψ)) + _
      rw [hfix i ψ hψ, hfix i _ ((hBp i).apply_mem hψ)]
      change _ = (h i ψ - (c i : ℂ) • ψ) + _
      rw [sub_add_cancel]
    rw [_root_.add_apply, _root_.add_apply, _root_.sum_apply, _root_.sum_apply,
      Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, ← Finset.sum_smul,
      Complex.ofReal_sum, add_assoc]

end MatterLattice

end YangMills

end LGT

end
