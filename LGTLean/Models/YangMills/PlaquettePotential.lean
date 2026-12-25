/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LatticeCommutator
import LGTLean.Net.OnSiteDynamics

/-!
# The magnetic energy on `ℤ^d` as a potential

The magnetic energies `β tr U_p + β̄ tr U_p†` of the plaquettes of `ℤ^d` are bounded self-adjoint
operators on the links (`LGT.YangMills.IsLinkBasis.isSelfAdjoint_magneticOperator`), of norm at most
`2 |β| N^5` (`LGT.YangMills.IsLinkBasis.norm_magneticOperator_le`). We collect them to a potential
`Φ` on the finite sets of links (`LGT.YangMills.IsLinkBasis.plaquettePotential`), whose term on `Z`
is the energy of the plaquette with the links `Z`, and show that it is a decaying potential
(`LGT.YangMills.IsLinkBasis.isDecayingPotential`): with the weights
`ω(t) = C ∏_i 2^{-|x_i|}` for the link `t` at the vertex `x`. By
`LGTLean.Net.OnSiteDynamics` the Yang–Mills Hamiltonian on `ℤ^d`, with its unbounded electric
energies, has a dynamics in infinite volume, for every coupling.
-/

open Filter ManyBody MeasureTheory Topology
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsFiniteMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-! ### Adjoints and norms -/

section Operators

variable {𝔼 : Type*}

theorem star_apply_ketL2 {I : Type*} (O : ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ)) (x y : I) :
    (star O) (ketL2 y) x = star (O (ketL2 x) y) := by
  rw [← inner_ketL2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ketL2]
  rfl

/-- The adjoint of a link variable is the link variable of the reversed step. -/
theorem IsLinkBasis.star_linkOperator (t : 𝔼 × Bool) (i j : n) :
    star (hb.linkOperator t i j) = hb.linkOperator (Prod.map id not t) j i := by
  have h1 : ∀ (k : κ) (f : Space D), b.repr f k = haarInner μ hD hU (b k) f := fun k f ↦ by
    rw [hb.haarInner_eq, basisInner_basis_left]
  have key : ∀ (r : Bool) (k l : κ), star (b.repr (stepMatrix D r i j (b l)) k) =
      b.repr (stepMatrix D (!r) j i (b k)) l := fun r k l ↦ by
    rw [h1, h1, star_haarInner]
    cases r
    · exact haarInner_linkU ..
    · change haarInner μ hD hU (linkUrev D i j (b l)) (b k) =
        haarInner μ hD hU (b l) (linkU D j i _)
      rw [← star_haarInner, ← haarInner_linkU, star_haarInner]
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [star_apply_ketL2]
  by_cases h : ∀ s ≠ t.1, x s = y s
  · have h2 := siteOperator_apply (hb.isIsometricMatrix t.2) t.1 i j fun s hs ↦ (h s hs).symm
    have h3 := siteOperator_apply (hb.isIsometricMatrix (!t.2)) t.1 j i h
    exact (congrArg star h2).trans ((key _ _ _).trans h3.symm)
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    have h2 := siteOperator_apply_of_ne (hb.isIsometricMatrix t.2) t.1 i j
      ⟨s, hs, hne.symm⟩
    have h3 := siteOperator_apply_of_ne (hb.isIsometricMatrix (!t.2)) t.1 j i ⟨s, hs, hne⟩
    exact (congrArg star h2).trans ((star_zero _).trans h3.symm)

theorem IsLinkBasis.conjTranspose_lineOperator (l : List (𝔼 × Bool)) :
    (hb.lineOperator l).conjTranspose = hb.lineOperator (reverseSteps l) := by
  rw [lineOperator, Matrix.conjTranspose_list_prod, lineOperator, reverseSteps, List.map_reverse,
    List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ ↦ ?_
  ext1 i j
  exact hb.star_linkOperator t j i

theorem reverseSteps_reverseSteps (l : List (𝔼 × Bool)) : reverseSteps (reverseSteps l) = l := by
  rw [reverseSteps, reverseSteps, List.map_reverse, List.reverse_reverse, List.map_map]
  refine (List.map_congr_left (g := id) fun t _ ↦ ?_).trans (List.map_id l)
  exact Prod.ext rfl (Bool.not_not t.2)

theorem IsLinkBasis.star_loopOperator (l : List (𝔼 × Bool)) :
    star (hb.loopOperator l) = hb.loopOperator (reverseSteps l) := by
  rw [loopOperator, ← Matrix.trace_conjTranspose, conjTranspose_lineOperator, loopOperator]

/-- **The magnetic energy of a plaquette is self-adjoint.** -/
theorem IsLinkBasis.isSelfAdjoint_magneticOperator (β : ℂ) (l : List (𝔼 × Bool)) :
    IsSelfAdjoint (hb.magneticOperator β l) := by
  rw [IsSelfAdjoint, magneticOperator, star_add, star_smul, star_smul, star_loopOperator,
    star_loopOperator, reverseSteps_reverseSteps, star_star, add_comm]

theorem norm_siteOperator_le {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {A : Matrix I I (Module.End ℂ M)} (hA : IsIsometricMatrix b A) (t : 𝔼)
    (i j : I) : ‖siteOperator hA t i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine (PiLp.norm_apply_le _ i).trans ?_
  exact (((hA.orthonormal t).orthogonalFamily.linearIsometry.norm_map _).trans
    ((embedL2 _).norm_map f)).le

theorem IsLinkBasis.norm_lineOperator_le (l : List (𝔼 × Bool)) (i j : n) :
    ‖hb.lineOperator l i j‖ ≤ (Fintype.card n : ℝ) ^ l.length := by
  induction l generalizing i j with
  | nil =>
    rw [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil, pow_zero]
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  | cons t l ih =>
    rw [lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons, pow_succ']
    refine (norm_sum_le_of_le (f := fun m ↦ hb.linkOperator t i m * hb.lineOperator l m j) _
      fun m _ ↦ (norm_mul_le _ _).trans (mul_le_mul (norm_siteOperator_le
        (hb.isIsometricMatrix t.2) t.1 i m) (ih m j) (norm_nonneg _) zero_le_one)).trans ?_
    simp

/-- **The norm of the magnetic energy of a plaquette.** -/
theorem IsLinkBasis.norm_magneticOperator_le (β : ℂ) (l : List (𝔼 × Bool)) :
    ‖hb.magneticOperator β l‖ ≤ 2 * ‖β‖ * (Fintype.card n : ℝ) ^ (l.length + 1) := by
  have h1 : ∀ l : List (𝔼 × Bool),
      ‖hb.loopOperator l‖ ≤ (Fintype.card n : ℝ) ^ (l.length + 1) := fun l ↦ by
    refine (norm_sum_le_of_le _ fun i _ ↦ hb.norm_lineOperator_le l i i).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_succ']
  have h2 : (reverseSteps l).length = l.length := by simp [reverseSteps]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_star]
  have h3 := h1 (reverseSteps l)
  rw [h2] at h3
  calc _ ≤ ‖β‖ * (Fintype.card n : ℝ) ^ (l.length + 1) +
        ‖β‖ * (Fintype.card n : ℝ) ^ (l.length + 1) := by
        gcongr
        exact h1 l
    _ = _ := by ring

end Operators

/-! ### Weights on the lattice -/

/-- The weight `∏_i 2^{-|x_i|}` of a vertex of `ℤ^d`. -/
def vertexWeight (x : Fin d → ℤ) : ℝ := ∏ i, (1 / 2 : ℝ) ^ (x i).natAbs

theorem vertexWeight_pos (x : Fin d → ℤ) : 0 < vertexWeight x :=
  Finset.prod_pos fun _ _ ↦ by positivity

theorem vertexWeight_le {x y : Fin d → ℤ} (h : ∀ i, |x i - y i| ≤ 1) :
    vertexWeight x ≤ 2 ^ d * vertexWeight y := by
  have h1 : (2 : ℝ) ^ d = ∏ _i : Fin d, 2 := by simp
  rw [vertexWeight, vertexWeight, h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  have h2 : (y i).natAbs ≤ (x i).natAbs + 1 := by have := abs_le.1 (h i); omega
  calc (1 / 2 : ℝ) ^ (x i).natAbs = 2 * (1 / 2) ^ ((x i).natAbs + 1) := by rw [pow_succ]; ring
    _ ≤ 2 * (1 / 2) ^ (y i).natAbs := by
      gcongr 2 * ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2

/-- A product of summable functions of the coordinates is summable. -/
theorem summable_prod_apply {Z : Type*} {g : Z → ℝ} (h0 : ∀ z, 0 ≤ g z) (hg : Summable g) (d : ℕ) :
    Summable fun x : Fin d → Z ↦ ∏ i, g (x i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : Fin d, ∑' z, g z)
    (fun x ↦ Finset.prod_nonneg fun i _ ↦ h0 (x i)) fun F ↦ ?_
  have h1 : F ⊆ Fintype.piFinset fun i ↦ F.image fun x ↦ x i := fun x hx ↦
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_image_of_mem _ hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun x _ _ ↦
    Finset.prod_nonneg fun i _ ↦ h0 (x i)).trans ?_
  rw [← Finset.prod_univ_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun z _ ↦ h0 z)
    fun i _ ↦ hg.sum_le_tsum _ fun z _ ↦ h0 z

theorem summable_vertexWeight : Summable (vertexWeight (d := d)) := by
  refine summable_prod_apply (g := fun z : ℤ ↦ (1 / 2 : ℝ) ^ z.natAbs) (fun z ↦ by positivity)
    ?_ d
  have h2 : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact .of_nat_of_neg (by simpa using h2) (by simpa using h2)

/-! ### The potential of the magnetic energy -/

/-- The links of a plaquette. -/
def plaquetteLinks (q : (Fin d → ℤ) × Fin d × Fin d) : Finset (IntLink d) :=
  ((plaquetteSteps q).map Prod.fst).toFinset

theorem mem_plaquetteLinks {q : (Fin d → ℤ) × Fin d × Fin d} {t : IntLink d} :
    t ∈ plaquetteLinks q ↔ ∃ s ∈ plaquetteSteps q, s.1 = t := by
  simp [plaquetteLinks]

theorem first_mem_plaquetteLinks (q : (Fin d → ℤ) × Fin d × Fin d) :
    (q.1, q.2.1) ∈ plaquetteLinks q :=
  mem_plaquetteLinks.2 ⟨((q.1, q.2.1), false), by simp [plaquetteSteps, intPlaquetteSteps], rfl⟩

theorem card_plaquetteLinks_le (q : (Fin d → ℤ) × Fin d × Fin d) : (plaquetteLinks q).card ≤ 4 :=
  (List.toFinset_card_le _).trans (by simp [plaquetteSteps, intPlaquetteSteps])

theorem card_plaquettesAt_singleton_le (t : IntLink d) :
    (plaquettesAt {t}).card ≤ d * d * 3 := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ 3
    fun p _ ↦ Finset.card_le_three).trans (le_of_eq ?_))
  simp

/-- The plaquettes with the links `Z`: at most one, for `Z` nonempty. -/
def plaquettesOn (Z : Finset (IntLink d)) : Finset ((Fin d → ℤ) × Fin d × Fin d) :=
  (plaquettesAt Z).filter fun q ↦ plaquetteLinks q = Z

theorem mem_plaquettesOn {Z : Finset (IntLink d)} {q : (Fin d → ℤ) × Fin d × Fin d} :
    q ∈ plaquettesOn Z ↔ q.2.1 < q.2.2 ∧ plaquetteLinks q = Z := by
  rw [plaquettesOn, Finset.mem_filter, mem_plaquettesAt]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
  obtain ⟨s, hs, h1⟩ := mem_plaquetteLinks.1 (first_mem_plaquetteLinks q)
  exact ⟨s, hs, by rw [h1, ← h.2]; exact first_mem_plaquetteLinks q⟩

theorem disjoint_plaquettesOn {Z Z' : Finset (IntLink d)} (h : Z ≠ Z') :
    Disjoint (plaquettesOn Z) (plaquettesOn Z') :=
  Finset.disjoint_left.2 fun _ hq hq' ↦
    h ((mem_plaquettesOn.1 hq).2.symm.trans (mem_plaquettesOn.1 hq').2)

/-- **The magnetic energy as a potential**: the term on a set `Z` of links is the energy
`β tr U_p + β̄ tr U_p†` of the plaquette with the links `Z`. -/
def IsLinkBasis.plaquettePotential (β : ℂ) (Z : Finset (IntLink d)) :
    ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ :=
  ∑ q ∈ plaquettesOn Z, hb.magneticOperator β (plaquetteSteps q)

/-- **The magnetic energy in a finite region** is the sum over the plaquettes with all links in the
region. -/
theorem IsLinkBasis.totalOn_plaquettePotential (β : ℂ) (Λ : Finset (IntLink d)) :
    Potential.totalOn Λ (hb.plaquettePotential β) =
      ∑ q ∈ plaquettesAt Λ with plaquetteLinks q ⊆ Λ,
        hb.magneticOperator β (plaquetteSteps q) := by
  classical
  rw [Potential.totalOn]
  simp only [plaquettePotential]
  rw [← Finset.sum_biUnion fun Z _ Z' _ h ↦ disjoint_plaquettesOn h]
  refine Finset.sum_congr (Finset.ext fun q ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_biUnion, Finset.mem_powerset, mem_plaquettesOn, Finset.mem_filter,
    mem_plaquettesAt]
  constructor
  · rintro ⟨Z, hZ, h, rfl⟩
    obtain ⟨s, hs, h1⟩ := mem_plaquetteLinks.1 (first_mem_plaquetteLinks q)
    exact ⟨⟨h, s, hs, h1 ▸ hZ (first_mem_plaquetteLinks q)⟩, hZ⟩
  · rintro ⟨⟨h, -⟩, h'⟩
    exact ⟨_, h', h, rfl⟩

theorem IsLinkBasis.norm_plaquettePotential_le (β : ℂ) (Z : Finset (IntLink d)) :
    ‖hb.plaquettePotential β Z‖ ≤
      ∑ _q ∈ plaquettesOn Z, 2 * ‖β‖ * (Fintype.card n : ℝ) ^ 5 :=
  norm_sum_le_of_le _ fun q _ ↦ hb.norm_magneticOperator_le β (plaquetteSteps q)

/-- The weight of the links of a plaquette, compared with one of them. -/
theorem sum_vertexWeight_plaquetteLinks_le {q : (Fin d → ℤ) × Fin d × Fin d} {t : IntLink d}
    (ht : t ∈ plaquetteLinks q) :
    ∑ t' ∈ plaquetteLinks q, vertexWeight t'.1 ≤ 4 * 2 ^ d * vertexWeight t.1 := by
  obtain ⟨s, hs, rfl⟩ := mem_plaquetteLinks.1 ht
  have h1 : ∀ t' ∈ plaquetteLinks q, vertexWeight t'.1 ≤ 2 ^ d * vertexWeight s.1.1 :=
    fun t' ht' ↦ by
      obtain ⟨s', hs', rfl⟩ := mem_plaquetteLinks.1 ht'
      exact vertexWeight_le fun i ↦ abs_sub_le_of_mem_intPlaquetteSteps hs' hs i
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have h2 : 0 ≤ 2 ^ d * vertexWeight s.1.1 := mul_nonneg (by positivity) (vertexWeight_pos _).le
  gcongr
  exact_mod_cast card_plaquetteLinks_le q

/-- **The magnetic energy on `ℤ^d` is a decaying potential**, for every coupling. -/
theorem IsLinkBasis.isDecayingPotential (β : ℂ) :
    IsDecayingPotential (hb.plaquettePotential (d := d) β) := by
  classical
  refine ⟨funext fun Z ↦ ?_, fun Z ↦ ?_, fun S₀ ↦ ?_⟩
  · rw [Pi.star_apply, plaquettePotential, star_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (hb.isSelfAdjoint_magneticOperator β _).star_eq
  · refine sum_mem fun q hq ↦ hb.magneticOperator_mem (fun s hs ↦ ?_) β
    rw [← (mem_plaquettesOn.1 hq).2]
    exact mem_plaquetteLinks.2 ⟨s, hs, rfl⟩
  set w := 2 * ‖β‖ * (Fintype.card n : ℝ) ^ 5 with hw
  have hw0 : 0 ≤ w := by positivity
  set C := ∑ t ∈ S₀, (vertexWeight t.1)⁻¹ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun t _ ↦ (inv_pos.2 (vertexWeight_pos t.1)).le
  -- the contribution of one set of links
  have h1 : ∀ (Z : Finset (IntLink d)) (g : (Fin d → ℤ) × Fin d × Fin d → IntLink d),
      (∀ q ∈ plaquettesOn Z, g q ∈ plaquetteLinks q) →
      ‖hb.plaquettePotential β Z‖ * ∑ t ∈ Z, C * vertexWeight t.1 ≤
        ∑ q ∈ plaquettesOn Z, w * (C * (4 * 2 ^ d * vertexWeight (g q).1)) := fun Z g hg ↦ by
    have h2 : 0 ≤ ∑ t ∈ Z, C * vertexWeight t.1 :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg hC0 (vertexWeight_pos _).le
    refine (mul_le_mul_of_nonneg_right (hb.norm_plaquettePotential_le β Z) h2).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ hw0
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h3 := sum_vertexWeight_plaquetteLinks_le (hg q hq)
    rwa [(mem_plaquettesOn.1 hq).2] at h3
  refine ⟨fun t ↦ C * vertexWeight t.1, (d * d * 3 : ℕ) * (w * (4 * 2 ^ d)),
    fun t ↦ mul_nonneg hC0 (vertexWeight_pos _).le, by positivity, fun t ht ↦ ?_,
    fun Λ t ↦ ?_, ?_⟩
  · rw [← inv_mul_cancel₀ (vertexWeight_pos t.1).ne']
    refine mul_le_mul_of_nonneg_right ?_ (vertexWeight_pos t.1).le
    exact Finset.single_le_sum (f := fun t : IntLink d ↦ (vertexWeight t.1)⁻¹)
      (fun t _ ↦ (inv_pos.2 (vertexWeight_pos t.1)).le) ht
  · refine (Finset.sum_le_sum fun Z hZ ↦ h1 Z (fun _ ↦ t) fun q hq ↦ ?_).trans ?_
    · rw [(mem_plaquettesOn.1 hq).2]
      exact (Finset.mem_filter.1 hZ).2
    have hv := (vertexWeight_pos t.1).le
    rw [← Finset.sum_biUnion fun Z _ Z' _ h ↦ disjoint_plaquettesOn h, Finset.sum_const,
      nsmul_eq_mul]
    calc _ ≤ ((d * d * 3 : ℕ) : ℝ) * (w * (C * (4 * 2 ^ d * vertexWeight t.1))) := by
          gcongr
          refine (Finset.card_le_card fun q hq ↦ ?_).trans (card_plaquettesAt_singleton_le t)
          obtain ⟨Z, hZ, hq'⟩ := Finset.mem_biUnion.1 hq
          obtain ⟨h2, h3⟩ := mem_plaquettesOn.1 hq'
          have h4 := (Finset.mem_filter.1 hZ).2
          rw [← h3, mem_plaquetteLinks] at h4
          obtain ⟨s, hs, h5⟩ := h4
          exact mem_plaquettesAt.2 ⟨h2, s, hs, Finset.mem_singleton.2 h5⟩
      _ = _ := by ring
  · have h2 : Summable fun q : (Fin d → ℤ) × Fin d × Fin d ↦
        w * (C * (4 * 2 ^ d * vertexWeight q.1)) := by
      have h3 := summable_vertexWeight (d := d).mul_of_nonneg
        (Summable.of_finite (f := fun _ : Fin d × Fin d ↦ (1 : ℝ)))
        (fun x ↦ (vertexWeight_pos x).le) fun _ ↦ zero_le_one
      simp only [mul_one] at h3
      exact ((h3.mul_left _).mul_left _).mul_left _
    refine summable_of_sum_le (c := ∑' q : (Fin d → ℤ) × Fin d × Fin d,
        w * (C * (4 * 2 ^ d * vertexWeight q.1)))
      (fun Z ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun t _ ↦
        mul_nonneg hC0 (vertexWeight_pos _).le)) fun F ↦ ?_
    refine (Finset.sum_le_sum fun Z _ ↦ h1 Z (fun q ↦ (q.1, q.2.1)) fun q _ ↦
      first_mem_plaquetteLinks q).trans ?_
    rw [← Finset.sum_biUnion fun Z _ Z' _ h ↦ disjoint_plaquettesOn h]
    refine h2.sum_le_tsum _ fun q _ ↦ ?_
    have := (vertexWeight_pos q.1).le
    positivity

end YangMills

end LGT

end
