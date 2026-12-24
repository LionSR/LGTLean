/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBoxes
import LGTLean.Models.YangMills.StrongCoupling
import LGTLean.Models.YangMills.VacuumState

/-!
# The vacuum at strong coupling does not depend on the boundary conditions

Let `H = a Σ_e E_e² + Σ_p (β Tr U_p + β̄ Tr U_p†)` be the Hamiltonian of a compact matrix group on
finite lattices with links in `ℤ^d`, plaquettes of at most four links and at most `2 (d - 1)`
plaquettes at a link. The condition of strong coupling is `160 e N (d - 1) |β| ≤ ρ c a` with
`0 < ρ < 1`, for `N × N` matrices and the gap `c` of the electric energy of a link
(`LGT.YangMills.IsUniformStrongCoupling`).

If two such lattices agree with `ℤ^d` on a box (`LGT.AgreesOnBox`), and `O` is an operator on a set
`A` of links that start at a distance of at least `m` from the boundary of the box, then the
expectation values of `O` in the two vacua differ by at most `8 (2^{1/2} e^{1/4})^{|A|} ‖O‖ ρ^m`
(`LGT.YangMills.IsLinkBasis.norm_vacuumState_sub_le_of_agreesOnBox`). The lattices may have
different sizes and different boundary conditions, for example periodic and open ones.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

section State

variable {κ : Type*} {o : κ} {V E 𝔼 : Type*} {η : E ↪ 𝔼} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}

theorem vacuumState_add (O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (O + O') = vacuumState o η Ω O + vacuumState o η Ω O' :=
  inner_add_right _ _ _

theorem vacuumState_smul (r : ℂ) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (r • O) = r * vacuumState o η Ω O :=
  inner_smul_right _ _ _

theorem vacuumState_sub (O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (O - O') = vacuumState o η Ω O - vacuumState o η Ω O' :=
  inner_sub_right _ _ _

theorem vacuumState_one (hΩ : ‖Ω‖ = 1) : vacuumState o η Ω 1 = 1 := by
  rw [vacuumState, one_apply_eq_self, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map, hΩ]
  simp

/-- The state is positive. -/
theorem vacuumState_star_mul_self (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (star O * O) = ((‖O (embedL2 (placeLinks o V η) Ω)‖ ^ 2 : ℝ) : ℂ) := by
  rw [vacuumState, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem norm_vacuumState_le (hΩ : ‖Ω‖ = 1) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ‖vacuumState o η Ω O‖ ≤ ‖O‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  have h := O.le_opNorm (embedL2 (placeLinks o V η) Ω)
  rwa [LinearIsometry.norm_map, hΩ, one_mul, ← mul_one ‖O‖, ← hΩ,
    ← (embedL2 (placeLinks o V η)).norm_map Ω]

end State

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι]

/-- **The condition of strong coupling, uniform in the lattice**: `160 e N (d - 1) |β| ≤ ρ c a` with
`0 < ρ < 1`, for `N × N` matrices, the gap `c` of the electric energy of a link, and the couplings
`a` of the electric and `β` of the magnetic energy. For the Kogut–Susskind Hamiltonian,
`a = g²/2` and `β = -1/(2 g²)`, it is `160 e N (d - 1) ≤ ρ c g⁴`. -/
structure IsUniformStrongCoupling (N d : ℕ) (c a : ℝ) (β : ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt_one : ρ < 1
  gap_pos : 0 < c
  electric_pos : 0 < a
  le : 160 * Real.exp 1 * N * (d - 1 : ℕ) * ‖β‖ ≤ ρ * (c * a)

variable {V E P : Type*} [Fintype P] [DecidableEq E]

theorem IsUniformStrongCoupling.isStrongCoupling {N d : ℕ} {c a : ℝ} {β : ℂ} {ρ : ℝ}
    (h : IsUniformStrongCoupling N d c a β ρ) {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1)) :
    IsStrongCoupling Λ N (fun _ ↦ a) plaq (fun _ ↦ (ρ : ℂ)⁻¹ * β) c (a * c)
      (2 * ‖(ρ : ℂ)⁻¹ * β‖ * N) 4 (2 * (d - 1)) := by
  refine isStrongCoupling_const Λ N h.gap_pos hlen hcard h.electric_pos ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.pos.le, mul_left_comm,
    inv_mul_le_iff₀ h.pos]
  exact h.le

theorem length_hypercubicOpenSquares_le {L d : ℕ}
    (p : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2}) :
    (hypercubicOpenSquares L d p).2.length ≤ 4 := by
  simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length]

theorem length_hypercubicSquares_le {L d : ℕ}
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    (hypercubicSquares L d p).2.length ≤ 4 := by
  simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]

variable {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  [Fintype V] [DecidableEq V] [Fintype E] {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d} {u : Fin d → ℤ} {L m : ℕ}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}

/-- A lattice that agrees with `ℤ^d` on a box, compared with the open lattice on this box. -/
theorem IsLinkBasis.norm_vacuumState_sub_open_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) (h : AgreesOnBox plaq η u L)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    {E₀' : ℝ} {Ω' : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)}
    (hΩ' : IsGroundVector (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d))
      (pureHamiltonian T (hypercubicOpen L d) (fun _ ↦ a) (hypercubicOpenSquares L d) fun _ ↦ β)
      E₀' Ω') {A : Finset (IntLink d)} (hA : ∀ t ∈ A, InBox u L m t.1) (hm : 1 ≤ m)
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) :
    ‖vacuumState o η Ω O - vacuumState o (openLinkEmb u L) Ω' O‖ ≤
      4 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * ρ ^ m := by
  classical
  have ho := agreesOnBox_hypercubicOpen (d := d) u L
  have hrange : ∀ e : HypercubicOpenLink L d, openLinkEmb u L e ∈ Set.range η := fun e ↦ by
    refine h.link _ _ (fun i ↦ ?_) ?_
    · have := (e.val.1 i).isLt
      push_cast
      omega
    · have := e.property
      omega
  choose σ' hσ' using hrange
  let σ : HypercubicOpenLink L d ↪ E := ⟨σ', fun e e' he ↦ (openLinkEmb u L).injective (by
    rw [← hσ', ← hσ', he])⟩
  have hση : σ.trans η = openLinkEmb u L := Function.Embedding.ext hσ'
  have hmap : ∀ q, (hypercubicOpenSquares L d q).2.steps.map (Prod.map (openLinkEmb u L) id) =
      ((hypercubicOpenSquares L d q).2.steps.map (Prod.map σ id)).map (Prod.map η id) := fun q ↦ by
    rw [List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    exact Prod.ext (hσ' t.1).symm rfl
  have hinj : Function.Injective (List.map (Prod.map η (id : Bool → Bool))) :=
    List.map_injective_iff.2 (η.injective.prodMap Function.injective_id)
  have hplaq : ∀ q, ∃ p, (plaq p).2.steps =
      (hypercubicOpenSquares L d q).2.steps.map (Prod.map σ id) := fun q ↦ by
    obtain ⟨p, hp⟩ := h.plaquette (fun i ↦ u i + ((q.val.val.1 i : ℕ) : ℤ)) q.val.val.2.val.1
      q.val.val.2.val.2 q.property (fun i ↦ by
        have := (q.val.val.1 i).isLt
        push_cast
        omega) (by have := q.val.property.1; omega) (by have := q.val.property.2; omega)
    exact ⟨p, hinj (by rw [hp, ← hmap, map_steps_hypercubicOpenSquares])⟩
  choose τ' hτ' using hplaq
  let τ : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2} ↪ P :=
    ⟨τ', fun q q' hq ↦ ho.injective q q' (by
      have h1 := hτ' q
      rw [hq, hτ' q'] at h1
      exact (List.map_injective_iff.2 (σ.injective.prodMap Function.injective_id) h1).symm)⟩
  rw [← hση]
  refine (hb.norm_vacuumState_sub_le hs.gap_pos hs.pos hs.lt_one
    (hs.isStrongCoupling hlen hcard) (hs.isStrongCoupling length_hypercubicOpenSquares_le
      card_filter_mem_links_hypercubicOpenSquares_le) hΩ hΩ' σ τ hτ' (fun _ ↦ rfl) (fun _ ↦ rfl)
    (lev := fun e ↦ boxLevel u L m (η e).1) (N := m)
    (fun p e he e' he' ↦ h.boxLevel_le m p he he') (fun p hp ↦ ?_)
    (fun e he ↦ boxLevel_eq_zero (hA _ he)) (fun e he ↦ ?_) hO).trans (le_of_eq (by norm_num))
  · obtain ⟨e, he⟩ := h.nonempty p
    obtain ⟨y, μ, ν, hμν, hy, hμ, hν, hst⟩ :=
      h.interior p e he (inBox_one_of_boxLevel_lt (hp e he))
    obtain ⟨q, hq⟩ := ho.plaquette y μ ν hμν hy hμ hν
    refine ⟨q, h.injective _ _ (hinj ?_)⟩
    rw [hst, ← hq, hmap]
    exact congrArg _ (hτ' q)
  · obtain ⟨e', he'⟩ := ho.link (η e).1 (η e).2 ((hA _ he).mono (by omega)) (by
      have := hA _ he (η e).2
      omega)
    exact ⟨e', η.injective ((hσ' e').trans he')⟩

variable {V' E' P' : Type*} [Fintype P'] [DecidableEq E'] [Fintype V'] [DecidableEq V'] [Fintype E']
  {Λ' : Lattice V' E'} {plaq' : P' → Σ x : V', Λ'.Path x x} {η' : E' ↪ IntLink d}
  {E₀' : ℝ} {Ω' : ℓ²((V' → Unit) × (E' → κ), ℂ)}

/-- **The vacuum does not depend on the boundary conditions, up to exponentially small terms.** Let
two finite lattices agree with `ℤ^d` on the box with corner `u` and side `L`, and let `O` be an
operator on the links in `A`, which start at a distance of at least `m` from the boundary of the
box. For the couplings `a`, `β` with `160 e N (d - 1) |β| ≤ ρ c a` the vacua `ω`, `ω'` satisfy

`|ω(O) - ω'(O)| ≤ 8 · 2^{|A|/2} e^{|A|/4} ‖O‖ ρ^m`.

The lattices are arbitrary outside the box. -/
theorem IsLinkBasis.norm_vacuumState_sub_le_of_agreesOnBox (hb : IsLinkBasis μ hD hU T b ev o c)
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) (h : AgreesOnBox plaq η u L)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    (h' : AgreesOnBox plaq' η' u L) (hlen' : ∀ p, (plaq' p).2.length ≤ 4)
    (hcard' : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq' p).2.links).card ≤ 2 * (d - 1))
    (hΩ' : IsGroundVector (pureBasis b V' E') (pureHamiltonian T Λ' (fun _ ↦ a) plaq' fun _ ↦ β)
      E₀' Ω') {A : Finset (IntLink d)} (hA : ∀ t ∈ A, InBox u L m t.1)
    {O : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hO : O ∈ (configNet (IntLink d) κ).region A) :
    ‖vacuumState o η Ω O - vacuumState o η' Ω' O‖ ≤
      8 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / 4)) * ρ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (norm_sub_le_of_le (norm_vacuumState_le hΩ.norm_eq_one O)
      (norm_vacuumState_le hΩ'.norm_eq_one O)).trans ?_
    have h1 : 1 ≤ √2 ^ A.card := one_le_pow₀ (Real.one_le_sqrt.2 one_le_two)
    have h2 : 1 ≤ Real.exp (A.card / 4) := Real.one_le_exp (by positivity)
    have h3 : ‖O‖ ≤ √2 ^ A.card * ‖O‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    have h4 : √2 ^ A.card * ‖O‖ ≤ √2 ^ A.card * ‖O‖ * Real.exp (A.card / 4) :=
      le_mul_of_one_le_right (by positivity) h2
    rw [pow_zero, mul_one]
    linarith [norm_nonneg O]
  · obtain ⟨E₁, Ω₁, hΩ₁⟩ := hb.exists_isGroundVector (Λ := hypercubicOpen L d)
      (plaq := hypercubicOpenSquares L d) (β := fun _ ↦ β) (a := fun _ ↦ a) hs.gap_pos.le
      fun _ ↦ hs.electric_pos
    have h1 := hb.norm_vacuumState_sub_open_le hs h hlen hcard hΩ hΩ₁ hA hm hO
    have h2 := hb.norm_vacuumState_sub_open_le hs h' hlen' hcard' hΩ' hΩ₁ hA hm hO
    rw [norm_sub_rev] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
    exact le_of_eq (by ring)

end YangMills

end LGT

end
