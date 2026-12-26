/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessVacuaTorus
import LGTLean.Examples.SelectedVacuumTorus
import LGTLean.Examples.TorusHeavyQuarks

/-!
# The area law for massless quarks on the square torus at strong coupling

The Kogut–Susskind Hamiltonian `H` of `SU(N)`, `N ≥ 3`, with one species of massless fermions on the
`L × L` torus, `L` even, without a truncation of the links, at strong coupling and fixed lattice
spacing.

* `LGT.YangMills.exists_hasTwoVacua_squareTorus`: `H` has two vacua and a gap on the gauge-invariant
  states, the theorem of `LGTLean/Examples/MasslessVacuaTorus.lean` on `LGT.squareTorus L`.
* `LGT.YangMills.exists_areaLaw_vacua_squareTorus`: **for every vertex `v` there is an orthonormal
  basis `φ₁`, `φ₂` of the low space that the density of fermions at `v` tells apart, and near each
  `φ_i` there is a state `χ_i` that satisfies the area law**, with a constant that does not depend
  on `L`. The state `χ_i` is the unique gauge-invariant ground state, with a gap, of `H + h_i`,
  where `h_i` is a gauge-invariant operator of bounded norm on a bounded number of links and
  vertices, and `1 - |⟨φ_i, χ_i⟩|² ≤ ϑ` for any given `ϑ > 0`.

There is no hypothesis on the ground states: the gap, the bound of the electric energies and the
order parameter are those of the first theorem.

**This does not bound the entropy of the vacua `φ_i` themselves**, only that of the states `χ_i`,
which are close to them in norm.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.TorusFolding
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

/-! ### The supports of the terms on a lattice of bounded degree -/

section Supports

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {z : ℕ}
  (hz : ∀ s, (Finset.univ.filter fun i ↦ s ∈ fermionSites plaq i).card ≤ z)

include hz

omit [Fintype V] in
/-- The links that end at a vertex. -/
theorem card_incident_le (v : V) :
    (Finset.univ.filter fun e ↦ v = Λ.src e ∨ v = Λ.dst e).card ≤ z := by
  refine le_trans (Finset.card_le_card_of_injOn Sum.inr (fun e he ↦ ?_)
    Sum.inr_injective.injOn) (hz (.inr v))
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    inr_mem_hopSites.2 (Finset.mem_filter.1 he).2⟩)

omit [Fintype V] in
theorem card_quarkLinks_inr_le (e : E) : (quarkLinks Λ plaq (.inr e)).card ≤ 2 * z := by
  have h1 : quarkLinks Λ plaq (.inr e) ⊆
      (Finset.univ.filter fun e' ↦ Λ.src e = Λ.src e' ∨ Λ.src e = Λ.dst e') ∪
        Finset.univ.filter fun e' ↦ Λ.dst e = Λ.src e' ∨ Λ.dst e = Λ.dst e' := fun e' he' ↦ by
    simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he' with (h | h) | h | h
    exacts [.inl (.inl h.symm), .inr (.inl h.symm), .inl (.inr h.symm), .inr (.inr h.symm)]
  have h2 := card_incident_le hz (Λ.src e)
  have h3 := card_incident_le hz (Λ.dst e)
  exact (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (by omega))

omit [Fintype V] in
/-- The support of a term has at most `3 (4 + 2 z)` sites, if the plaquettes have at most four
links and `z` is a bound of the number of terms at a site. -/
theorem card_quarkSites_le (hp : ∀ p, (plaq p).2.links.card ≤ 4) (i : P ⊕ E) :
    (quarkSites Λ plaq i).card ≤ 3 * (4 + 2 * z) := by
  have h1 : (quarkLinks Λ plaq i).card ≤ 4 + 2 * z := by
    rcases i with p | e
    · exact (hp p).trans (by omega)
    · exact (card_quarkLinks_inr_le hz e).trans (by omega)
  calc _ ≤ (quarkLinks Λ plaq i).card * 3 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun _ _ ↦ Finset.card_le_three
    _ ≤ _ := by omega

omit [Fintype V] in
/-- A site is in at most `(z + 1) (3 z)` supports. -/
theorem card_filter_quarkSites_le (s : E ⊕ V) :
    (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ (z + 1) * (3 * z) := by
  classical
  -- the links at the site
  let F : Finset E := Finset.univ.filter fun e ↦ s ∈ hopSites Λ e
  have hF : F.card ≤ z + 1 := by
    rcases s with e | v
    · have h1 : F ⊆ {e} := fun e' he' ↦ by
        have := inl_mem_hopSites.1 (Finset.mem_filter.1 he').2
        simp [this]
      exact (Finset.card_le_card h1).trans (by simp)
    · refine (le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
        (card_incident_le hz v)).trans (Nat.le_succ _)
      exact inr_mem_hopSites
  -- the terms at a link
  have hT : ∀ e, (Finset.univ.filter fun i ↦ e ∈ quarkLinks Λ plaq i).card ≤ 3 * z := fun e ↦ by
    have h1 : (Finset.univ.filter fun i ↦ e ∈ quarkLinks Λ plaq i) ⊆
        (Finset.univ.filter fun i ↦ (.inl e : E ⊕ V) ∈ fermionSites plaq i) ∪
          (quarkLinks Λ plaq (.inr e)).map Function.Embedding.inr := by
      rintro (p | e') hi
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        exact Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_filter.1 hi).2
      · refine Finset.mem_union_right _ (Finset.mem_map_of_mem _ ?_)
        have h2 := (Finset.mem_filter.1 hi).2
        simp only [quarkLinks, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
        rcases h2 with (h | h) | h | h
        exacts [.inl (.inl h.symm), .inr (.inl h.symm), .inl (.inr h.symm), .inr (.inr h.symm)]
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map]
    have h2 := hz (.inl e)
    have h3 := card_quarkLinks_inr_le hz e
    omega
  have h1 : (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i) ⊆
      F.biUnion fun e ↦ Finset.univ.filter fun i ↦ e ∈ quarkLinks Λ plaq i := fun i hi ↦ by
    obtain ⟨e, he, hs⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hi).2
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  exact (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hT e).trans
    (Nat.mul_le_mul_right _ hF))

end Supports

/-! ### The square torus -/

section Square

variable {L : ℕ}

/-- The vertices of the square torus and of the hypercubic torus of dimension two. -/
def squareVertex (L : ℕ) : (Fin 2 → ZMod L) ≃ ZMod L × ZMod L := finTwoArrowEquiv _

/-- The links of the square torus and of the hypercubic torus of dimension two. -/
def squareLink (L : ℕ) : (Fin 2 → ZMod L) × Fin 2 ≃ (ZMod L × ZMod L) × Bool :=
  (squareVertex L).prodCongr finTwoEquiv

theorem squareTorus_src_squareLink (e : (Fin 2 → ZMod L) × Fin 2) :
    (squareTorus L).src (squareLink L e) = squareVertex L ((hypercubicTorus L 2).src e) := rfl

theorem squareTorus_dst_squareLink (e : (Fin 2 → ZMod L) × Fin 2) :
    (squareTorus L).dst (squareLink L e) = squareVertex L ((hypercubicTorus L 2).dst e) := by
  obtain ⟨x, i⟩ := e
  fin_cases i <;> refine Prod.ext ?_ ?_ <;>
    simp [squareLink, squareVertex, finTwoEquiv, finTwoArrowEquiv]

/-- The square torus is connected. -/
theorem connected_squareTorus [NeZero L] (hL : 2 ≤ L) (A : Set (ZMod L × ZMod L))
    (hA : ∀ e, (squareTorus L).src e ∈ A ↔ (squareTorus L).dst e ∈ A) :
    (∀ v, v ∈ A) ∨ ∀ v, v ∉ A := by
  have h1 := hypercubicTorus_connected (D := 2) hL (squareVertex L ⁻¹' A) fun e ↦ by
    have h2 := hA (squareLink L e)
    rwa [squareTorus_src_squareLink, squareTorus_dst_squareLink] at h2
  refine h1.imp (fun h v ↦ ?_) fun h v ↦ ?_
  · simpa using h ((squareVertex L).symm v)
  · simpa using h ((squareVertex L).symm v)

/-- A torus of even size has a two-colouring. -/
theorem exists_twoColouring_squareTorus (hL : Even L) : ∃ s : ZMod L × ZMod L → Bool,
    ∀ e, s ((squareTorus L).dst e) = !s ((squareTorus L).src e) := by
  obtain ⟨c, hc⟩ := exists_twoColouring (D := 2) hL
  refine ⟨c ∘ (squareVertex L).symm, fun e ↦ ?_⟩
  obtain ⟨e, rfl⟩ := (squareLink L).surjective e
  rw [squareTorus_src_squareLink, squareTorus_dst_squareLink]
  simpa using hc e

/-- **The walls on the square torus**: at least four for all numbers of fermions `0` or `N` other
than the two patterns. -/
theorem four_le_sum_wallEnergy_squareTorus [NeZero L] (hL : 2 ≤ L) {N : ℕ} (hN : 0 < N)
    {s : ZMod L × ZMod L → Bool}
    (hs : ∀ e, s ((squareTorus L).dst e) = !s ((squareTorus L).src e))
    {k : ZMod L × ZMod L → ℕ} (hk : ∀ v, k v = 0 ∨ k v = N)
    (h0 : ∃ v, k v ≠ if s v then N else 0) (h1 : ∃ v, k v ≠ if s v then 0 else N) :
    4 ≤ ∑ e, wallEnergy N (k ((squareTorus L).src e)) (k ((squareTorus L).dst e)) := by
  obtain ⟨v, hv⟩ := h0
  obtain ⟨w, hw⟩ := h1
  have h2 := two_mul_le_sum_wallEnergy (D := 2) hL hN (c := s ∘ squareVertex L)
    (k := k ∘ squareVertex L) (fun y i ↦ by
      have h3 := hs (squareLink L (y, i))
      rw [squareTorus_src_squareLink, squareTorus_dst_squareLink] at h3
      exact h3)
    (fun y ↦ hk _) ⟨(squareVertex L).symm v, by simpa using hv⟩
    ⟨(squareVertex L).symm w, by simpa using hw⟩
  refine le_trans (by norm_num) (h2.trans_eq ?_)
  rw [← Equiv.sum_comp (squareLink L) fun e ↦
    wallEnergy N (k ((squareTorus L).src e)) (k ((squareTorus L).dst e))]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [squareTorus_src_squareLink, squareTorus_dst_squareLink]
  rfl

/-- Different plaquettes of the square torus have different sets of links. -/
theorem links_squareTorusPlaquettes_injective (hL : 2 ≤ L) {v w : ZMod L × ZMod L}
    (h : (squareTorusPlaquettes L v).2.links = (squareTorusPlaquettes L w).2.links) : v = w := by
  have h0 := MatterLattice.one_ne_zero_zmod hL
  have hs : ∀ v e, e ∈ (squareTorusPlaquettes L v).2.links ↔ e = (v, false) ∨
      e = ((v.1 + 1, v.2), true) ∨ e = ((v.1, v.2 + 1), false) ∨ e = (v, true) := fun v e ↦ by
    simp [squarePlaquette, Lattice.Path.links]
  have h1 := (hs w _).1 (h ▸ (hs v (v, false)).2 (.inl rfl))
  have h2 := (hs w _).1 (h ▸ (hs v (v, true)).2 (.inr (.inr (.inr rfl))))
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  simp only [Prod.mk.injEq, reduceCtorEq, and_true, and_false, or_false, false_or] at h1 h2
  rcases h1 with h1 | h1
  · exact Prod.ext h1.1 h1.2
  · rcases h2 with h2 | h2
    · exact absurd (h1.1.symm.trans h2.1) (left_ne_add.2 h0)
    · exact Prod.ext h2.1 h2.2

end Square

end MatterSites

open MatterSites RepFunctions MatterLattice

section Density

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem abs_density_le (v : V) (x : E ⊕ V → κ × Finset n) :
    |((x (.inr v)).2.card / Fintype.card n : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast (x (.inr v)).2.card_le_univ) (by positivity)

variable (n κ E) in
/-- **The density of fermions at a vertex**, `n_v / N`, as a bounded operator. -/
def densityOp (v : V) : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (fun x ↦ (x (.inr v)).2.card / Fintype.card n) 1 (abs_density_le v)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem densityOp_apply (v : V) (ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) (x : E ⊕ V → κ × Finset n) :
    densityOp n κ E v ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x := rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [LinearOrder n] in
theorem norm_densityOp_le (v : V) : ‖densityOp n κ E v‖ ≤ 1 := by
  refine (densityOp n κ E v).opNorm_le_bound zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  refine lp.norm_mono two_ne_zero fun x ↦ ?_
  rw [densityOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (div_le_one_of_le₀ (by exact_mod_cast (x (.inr v)).2.card_le_univ) (by positivity))

omit [LinearOrder n] in
/-- The density is an even operator of its vertex. -/
theorem densityOp_mem_evenNet (q : V → Finset n → ℂ) (r : V ↪ ℕ) (v : V) :
    densityOp n κ E v ∈ (evenNet κ q ∅ r).region {.inr v} := by
  let _ := rankOrder r
  have h1 : densityOp n κ E v ∈ symmetricSpace (fun (_ : Empty) _ ↦ (0 : ℝ)) (fun _ ↦ ∅)
      (vertexParity (E := E) (κ := κ) q ∅) vertexRel Set.univ ∅ {.inr v} :=
    diagonal_mem_symmetricSpace (Set.mem_univ _) (densityOp_apply v)
      (fun x y hxy ↦ by rw [hxy _ (Finset.mem_singleton_self _)]) (fun U hU' ↦ hU'.elim)
  exact ((mem_symmetricSpace (Set.mem_univ _)).1 h1).1

/-- The density is a gauge-invariant operator. -/
theorem isPhysicalOperator_densityOp (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (v : V) :
    IsPhysicalOperator b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) o ∅
      (densityOp n κ E v) where
  gauge g := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    let f := fun x : E ⊕ V → κ × Finset n ↦ (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ)
    refine (apply_eq_mul_of_forall_ne_zero (f := f) (g := f) (fun x y hxy ↦ ?_)
      (densityOp_apply v ψ) x).trans (densityOp_apply v _ x).symm
    simp only [f]
    rw [card_eq_of_gaugeL2_ne_zero hl hr hU g hxy v])
  idle s := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    let f := fun x : E ⊕ V → κ × Finset n ↦ (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ)
    refine (apply_eq_mul_of_forall_ne_zero (U := idleOp b o s) (f := f) (g := f) (fun x y hxy ↦ ?_)
      (densityOp_apply v ψ) x).trans (densityOp_apply v _ x).symm
    by_contra h0
    refine hxy ?_
    rw [idleOp_ketL2]
    change _ * ketL2 y x = 0
    rw [ketL2_apply, ite_eq_right fun h1 ↦ h0 (congrArg f h1), mul_zero])

end Density

/-- **The state that a local term selects**, on the square torus. There are a self-adjoint, even and
gauge-invariant operator `h` on at most `m₀` links and vertices, `‖h‖ ≤ J₀`, and a normalized ground
state `χ` of `H + h` on the gauge-invariant states with a gap `Δ`, such that `1 - |⟨φ, χ⟩|² ≤ ϑ`,
and for every `a' × b'` rectangle the entropy in `χ` of the fermions at its vertices and of the
links that begin there is at most `S (a' + b')`. -/
def IsSelectedVacuum {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ : Type*} (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
    {L : ℕ} [NeZero L] (β : ZMod L × ZMod L → ℂ) (t : (ZMod L × ZMod L) × Bool → ℂ) (a : ℝ)
    (r : ZMod L × ZMod L ↪ ℕ) (S J₀ ϑ Δ : ℝ) (m₀ : ℕ)
    (φ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) : Prop :=
  ∃ (Z : Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L))
    (h : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n) →L[ℂ]
      ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n))
    (χ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)) (E₁ : ℝ),
    (Z.card ≤ m₀ ∧ h ∈ (evenNet κ (fockSign (ZMod L × ZMod L) n) ∅ r).region Z ∧ IsSelfAdjoint h ∧
      IsPhysicalOperator b (FermionFock.basis n) (squareTorus L) (fun _ ↦ FermionFock.matter D) o ∅
        h ∧ ‖h‖ ≤ J₀) ∧
    IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
        (fun _ ↦ FermionFock.matter D) o ∅) (latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
      (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i + h) χ E₁ Δ ∧
    1 - ‖⟪φ, χ⟫_ℂ‖ ^ 2 ≤ ϑ ∧
    ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
      fermionEntropy (squareTorus L) (fockSign (ZMod L × ZMod L) n) r χ (torusRectangle s a' b') ≤
        ENNReal.ofReal (S * (a' + b'))

/-- A bound of the mean energy for normalized states, for all states. -/
theorem mean_le_mul_norm_sq {X : Type*} {W : Submodule ℂ ℓ²(X, ℂ)} {g : X → ℝ} {ε : ℝ}
    (h : ∀ φ ∈ W, ‖φ‖ = 1 → Summable (fun x ↦ g x * ‖φ x‖ ^ 2) ∧ ∑' x, g x * ‖φ x‖ ^ 2 ≤ ε)
    {w : ℓ²(X, ℂ)} (hw : w ∈ W) :
    Summable (fun x ↦ g x * ‖w x‖ ^ 2) ∧ ∑' x, g x * ‖w x‖ ^ 2 ≤ ε * ‖w‖ ^ 2 := by
  by_cases h0 : w = 0
  · subst h0
    simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
  obtain ⟨h1, h2⟩ := h (((‖w‖⁻¹ : ℝ) : ℂ) • w) (W.smul_mem _ hw) (by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn])
  have h3 : ∀ x, g x * ‖w x‖ ^ 2 =
      ‖w‖ ^ 2 * (g x * ‖(((‖w‖⁻¹ : ℝ) : ℂ) • w : ℓ²(X, ℂ)) x‖ ^ 2) := fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    field_simp
  simp only [h3]
  refine ⟨h1.mul_left _, ?_⟩
  rw [tsum_mul_left, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-- **The two vacua on the square torus.** For `SU(N)`, `N ≥ 3`, with massless quarks: the theorem
`LGT.YangMills.exists_hasTwoVacua_specialUnitary` on `LGT.squareTorus L`, `L` even and large. -/
theorem exists_hasTwoVacua_squareTorus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ {K ε : ℝ}, 1 ≤ K → 0 < ε → ε < 1 → ∃ (x₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧
        ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
          ∀ {a θ : ℝ} {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
            (r : ZMod L × ZMod L ↪ ℕ),
          0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
          (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
          HasTwoVacua b ev o (squareTorus L) (squareTorusPlaquettes L) β t a r
            (18 * L ^ 2 * Real.exp (-(L ^ 2 / 2)) * (θ ^ 2 / (a * fundamentalCasimir (Fin N))))
            ((1 - ε) * (4 * N) * (θ ^ 2 / (a * fundamentalCasimir (Fin N)))) ε := by
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_hasTwoVacua_specialUnitary hN μ hT
  refine ⟨κ, b, ev, o, hb, fun {K ε} hK hε hε1 ↦ ?_⟩
  obtain ⟨x₀, n₀, hx₀, H⟩ := H (3 * (4 + 2 * 4)) ((4 + 1) * (3 * 4)) 3 (w := 4) (by norm_num) hK hε
    hε1
  refine ⟨x₀, max n₀ 2, hx₀, ?_⟩
  intro L _ hLeven hL a θ t β r ha hθ hθa ht hteq hβ hβle
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hLn : n₀ ≤ L ^ 2 := ((le_max_left _ _).trans hL).trans (Nat.le_self_pow two_ne_zero L)
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  obtain ⟨s, hs⟩ := exists_twoColouring_squareTorus hLeven
  have hcardV : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by simp [ZMod.card, sq]
  have hcard : Fintype.card ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) =
      3 * Fintype.card (ZMod L × ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod _ Bool, Fintype.card_bool]; ring
  have hsq := isSquareLattice_squareTorus hL2
  have hz : ∀ s, (Finset.univ.filter fun i ↦ s ∈ fermionSites (squareTorusPlaquettes L) i).card ≤
      4 := fun s ↦ card_filter_fermionSites_squareTorus_le s
  have hl4 : ∀ p, (squareTorusPlaquettes L p).2.links.card = 4 := fun p ↦ by
    rw [Lattice.Path.links_eq_toFinset_linkList]
    exact (List.toFinset_card_of_nodup (hsq.nodup p)).trans rfl
  have h := H (Λ := squareTorus L) (plaq := squareTorusPlaquettes L) (β := β) (t := t) (s := s) r
    (hLn.trans_eq hcardV.symm) hcard hs (connected_squareTorus hL2) hsq.nodup (fun _ ↦ rfl)
    (fun p ↦ by rw [hl4]; omega) (fun p p' ↦ links_squareTorusPlaquettes_injective hL2)
    (card_quarkSites_le hz fun p ↦ (hl4 p).le) (card_filter_quarkSites_le hz)
    (fun m hm h0 h1 ↦ four_le_sum_wallEnergy_squareTorus hL2 (by omega) hs hm h0 h1)
    ha hθ hθa ht hteq hβ hβle
  rw [hcard, hcardV] at h
  convert h using 3 <;> push_cast <;> ring

/-- **The area law near the two vacua on the square torus.** For a compact group with fermions of
mass zero and all `a > 0`, `B ≥ 0`, `Δ > 0`, `ε₀ > 0`, `ε_E` and `ϑ > 0` there are `S ≥ 0`, `J₀`,
`m₀` and `δ₀ > 0` with the following property. Let `Ψ` be two low states with the gap `Δ` and a
splitting `δ ≤ δ₀`, let the mean of `E_e²` be at most `ε_E` in the normalized states of their span,
and let the density at a vertex `v` be diagonal in an orthonormal basis `φ` of the span with two
values at a distance of at least `ε₀`. Then a local term selects a state near each `φ_i` that
satisfies the area law (`LGT.YangMills.IsSelectedVacuum`). -/
theorem IsLinkBasis.exists_isSelectedVacuum {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) {a B Δ ε₀ ϑ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    (hε₀ : 0 < ε₀) (hϑ : 0 < ϑ) (εE : ℝ) :
    ∃ (S J₀ δ₀ : ℝ) (m₀ : ℕ), 0 ≤ S ∧ 0 < δ₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ} (r : ZMod L × ZMod L ↪ ℕ)
        {Ψ φ : Bool → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n)}
        {En m : Bool → ℝ} {E₀ δ : ℝ} {v : ZMod L × ZMod L},
      (∀ e, ‖t e‖ ≤ B) → (∀ p, ‖β p‖ ≤ B) →
      IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis n) (squareTorus L)
          (fun _ ↦ FermionFock.matter D) o ∅) (latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
        (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ En E₀ δ Δ →
      δ ≤ δ₀ →
      (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 → ∀ e,
        Summable (fun x : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × Finset n ↦
          ev (x (.inl e)).1 * ‖φ x‖ ^ 2) ∧
        ∑' x : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × Finset n,
          ev (x (.inl e)).1 * ‖φ x‖ ^ 2 ≤ εE) →
      Orthonormal ℂ φ → Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) →
      (∀ i j, ⟪φ i, densityOp n κ _ v (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) →
      (∀ i j, i ≠ j → ε₀ ≤ |m i - m j|) →
      ∀ i, IsSelectedVacuum b ev o β t a r S J₀ ϑ (Δ / 2) m₀ (φ i) := by
  obtain ⟨S, J₀, δ₀, m₀, hS, hδ₀, HA⟩ := hb.exists_fermionEntropy_le_selected_torus
    (M₁ := 0) hT hTh (FermionFock.basis n) ∅ ha le_rfl hB hΔ hε₀ hϑ 1 0 εE 2
  refine ⟨S, J₀, δ₀, m₀, hS, hδ₀, ?_⟩
  intro L _ hL t β r Ψ φ En m E₀ δ v ht hβ h1 hδ h2 h4 h5 h6 h7 i
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := ZMod L × ZMod L) hU
  have hm : IsBoundedLatticeMatter (FermionFock.basis n) (fun _ : ZMod L × ZMod L ↦
      FermionFock.matter D) (fun _ : (ZMod L × ZMod L) × Bool ↦ a) β t (fun _ _ ↦ 0) a a B 0 :=
    { le_electric := fun _ ↦ le_rfl
      electric_le := fun _ ↦ le_rfl
      plaquette_le := hβ
      hopping_le := ht
      mass_le := fun _ _ ↦ by simp
      unitary := hF.unitary
      mass_invariant := fun _ g ↦ by
        have h8 : diagonalEnd (FermionFock.basis n) (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 :=
          (FermionFock.basis n).ext fun k ↦ by rw [diagonalEnd_basis]; simp
        rw [h8]
        exact Commute.zero_right _ }
  have hM : ∀ e, ∀ w ∈ Submodule.span ℂ (Set.range Ψ),
      Summable (fun x : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × Finset n ↦
        ev (x (.inl e)).1 * ‖w x‖ ^ 2) ∧
      ∑' x : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × Finset n,
        ev (x (.inl e)).1 * ‖w x‖ ^ 2 ≤ εE * ‖w‖ ^ 2 := fun e w hw ↦
    mean_le_mul_norm_sq (g := fun x ↦ ev (x (.inl e)).1) (fun φ hφ hφ1 ↦ h2 φ hφ hφ1 e) hw
  have hY : ∀ s ∈ ({.inr v} : Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L)),
      ∀ s' ∈ ({.inr v} : Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L)),
        ∃ p : (squareTorus L).Path (siteVertex (squareTorus L) s) (siteVertex (squareTorus L) s'),
          p.length ≤ 0 := fun s hs s' hs' ↦ by
    rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs']
    exact ⟨.nil _, le_rfl⟩
  have hA := isSelfAdjoint_mulOp (fun x : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L →
    κ × Finset n ↦ ((x (.inr v)).2.card / Fintype.card n : ℝ)) 1 (abs_density_le v)
  have h8 := HA (L := L) hL (J := Bool) hm hF r h1 hδ (by simp) hM (Finset.card_singleton _) hY
    (densityOp_mem_evenNet _ r v) (isPhysicalOperator_densityOp hl hr hU v) hA
    (norm_densityOp_le v) (v := φ) (mv := m) h4 h5 h6 h7 i
  exact h8

/-- **The area law for massless quarks near each of the two vacua**, on the square torus. Let
`N ≥ 3`. There is an eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for all
`K ≥ 1` and `0 < ε < 1` there is `x₀ > 0` with the following property. For all `a > 0`,
`0 < θ ≤ x₀ a` and `ϑ > 0` there are `S ≥ 0`, `J₀`, `m₀` and `L₀`, such that for every even
`L ≥ L₀`, all real hopping amplitudes with `|t_e| = θ` and all real coefficients of the plaquettes
with `|β_p| ≤ K θ` the Hamiltonian `H` without mass and without truncation has

* two orthonormal low eigenvectors on the gauge-invariant states with a splitting of at most
  `18 L² e^{-L²/2} j` and the gap `(1 - ε) 4 N j`, `j = θ²/(a C_F)`;
* for every vertex `v` an orthonormal basis `φ` of their span in which the form of the density
  `n_v / N` is diagonal, with two values that add up to one and have a distance of at least `1 - ε`;
* near each `φ_i` a state that a gauge-invariant local term selects and that satisfies the area law
  (`LGT.YangMills.IsSelectedVacuum`): it is the ground state of `H + h` with the gap
  `(1 - ε) 2 N j`, where `h` acts on at most `m₀` links and vertices and `‖h‖ ≤ J₀`, the
  square of its overlap with `φ_i` is at least `1 - ϑ`, and the entropy of every `a' × b'` rectangle
  is at most `S (a' + b')`.

`S`, `J₀` and `m₀` do not depend on `L`. The entropy of `φ_i` itself is not bounded. -/
theorem exists_areaLaw_vacua_squareTorus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ {K ε : ℝ}, 1 ≤ K → 0 < ε → ε < 1 → ∃ x₀ : ℝ, 0 < x₀ ∧
        ∀ {a θ ϑ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → 0 < ϑ →
        ∃ (S J₀ : ℝ) (m₀ L₀ : ℕ), 0 ≤ S ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
          ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {β : ZMod L × ZMod L → ℂ}
            (r : ZMod L × ZMod L ↪ ℕ),
          (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) → (∀ p, star (β p) = β p) →
          (∀ p, ‖β p‖ ≤ K * θ) →
          ∃ (Ψ : Bool → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L)
              (κ × Finset (Fin N))) (En : Bool → ℝ) (E₀ : ℝ),
            IsGappedGroundSpaceOn (physicalSubspace b (FermionFock.basis (Fin N)) (squareTorus L)
                (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
              (latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
              (∑ i, quarkTerm b (squareTorus L) (squareTorusPlaquettes L) β t r i) Ψ En E₀
              (18 * L ^ 2 * Real.exp (-(L ^ 2 / 2)) *
                (θ ^ 2 / (a * fundamentalCasimir (Fin N))))
              ((1 - ε) * (4 * N) * (θ ^ 2 / (a * fundamentalCasimir (Fin N)))) ∧
            ∀ v : ZMod L × ZMod L, ∃ (φ : Bool → ConfigL2
                ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset (Fin N))) (m : Bool → ℝ),
              Orthonormal ℂ φ ∧
              Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
              (∀ i j, ⟪φ i, densityOp (Fin N) κ _ v (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
              m false + m true = 1 ∧ 1 - ε ≤ |m false - m true| ∧
              ∀ i, IsSelectedVacuum b ev o β t a r S J₀ ϑ
                ((1 - ε) * (2 * N) * (θ ^ 2 / (a * fundamentalCasimir (Fin N)))) m₀ (φ i) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hb, H⟩ := exists_hasTwoVacua_squareTorus hN μ hT
  refine ⟨κ, b, ev, o, hb, fun {K ε} hK hε hε1 ↦ ?_⟩
  obtain ⟨x₀, L₁, hx₀, H⟩ := H hK hε hε1
  refine ⟨x₀, hx₀, fun {a θ ϑ} ha hθ hθa hϑ ↦ ?_⟩
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε1' : 0 < 1 - ε := by linarith
  set j := θ ^ 2 / (a * fundamentalCasimir (Fin N)) with hj
  have hj0 : 0 < j := by positivity
  have hΔ : 0 < (1 - ε) * (4 * N) * j := by positivity
  obtain ⟨S, J₀, δ₀, m₀, hS, hδ₀, HA⟩ := hb.exists_isSelectedVacuum hT hTh ha
    (B := K * θ) (by positivity) hΔ hε1' hϑ ε
  obtain ⟨n₁, hn₁⟩ := exists_volume 3 (div_pos hδ₀ hj0)
  refine ⟨S, J₀, m₀, max (max L₁ n₁) 2, hS, ?_⟩
  intro L _ hLeven hL t β r ht hteq hβ hβle
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL1 : max L₁ n₁ ≤ L := (le_max_left _ _).trans hL
  obtain ⟨Ψ, En, E₀, h1, h2, h3⟩ :=
    H L hLeven ((le_max_left _ _).trans hL1) r ha hθ hθa ht hteq hβ hβle
  have hδle : 18 * L ^ 2 * Real.exp (-(L ^ 2 / 2)) * j ≤ δ₀ := by
    have h4 := hn₁ (L ^ 2) (((le_max_right _ _).trans hL1).trans (Nat.le_self_pow two_ne_zero L))
    rw [le_div_iff₀ hj0] at h4
    refine le_trans (le_of_eq ?_) h4
    push_cast
    ring_nf
  refine ⟨Ψ, En, E₀, h1, fun v ↦ ?_⟩
  obtain ⟨φ, m, h4, h5, h6, h7⟩ := h3 v (densityOp_apply v)
  refine ⟨φ, m, h4, h5, h6, (h7 false true (by decide)).1, (h7 false true (by decide)).2, ?_⟩
  have h8 := HA L hL2 r (fun e ↦ (hteq e).trans_le (le_mul_of_one_le_left hθ.le hK)) hβle h1 hδle h2
    h4 h5 h6 fun i j hij ↦ (h7 i j hij).2
  have h9 : (1 - ε) * (4 * N) * j / 2 = (1 - ε) * (2 * N) * j := by ring
  rwa [h9] at h8

end YangMills

end LGT

end
