/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingAreaLaw
import LGTLean.Models.SU2Lattice.EntropyAreaLaw
import LGTLean.Net.HermitianNorm
import LGTLean.States.PEPS.GappedPlanarGauge

/-!
# Strongly coupled gauge theories on the square lattice are approximated by PEPS

The pure Kogut–Susskind Hamiltonians of compact QED with a flux cutoff, of the `ℤ_N` theory and of
`SU(2)` with a cutoff of the spins, on the `L × L` square lattice with an open boundary, at strong
coupling. The gap is uniform in the size, so the ground state is within `1/L` of a projected
entangled pair state with bond dimension at most `C L^c`, by
`LGTLean/States/PEPS/GappedPlanarGauge.lean`. There is no hypothesis on the gap.

Every vertex of the `L × L` lattice carries a right and an upper link. The links that leave the
square lie in no plaquette and have an electric energy only, so they are without flux in the ground
state.

**Scope restriction (strong coupling, cutoff):** `C` and `c` depend on the couplings and **on the
number of states of a link, hence on the cutoff**, in contrast with the area law in
`LGTLean/Reduction/ProductVacuum/EntropyBound.lean`. The approximating state is not shown to be
gauge invariant. See
`docs/paper-gaps/area_law_strong_coupling.tex` and `docs/conjectures/area_law_2d.md`.

## Main definitions

* `LGT.PlanarLinks.squareLinks`, `LGT.PlanarLinks.plaquette` — the lattice and its plaquettes.

## Main results

* `LGT.PlanarLinks.exists_peps_of_weakPerturbation` — a weak plaquette interaction of any type.
* `LGT.PlanarLinks.exists_peps_hamiltonianKS`, `LGT.PlanarLinks.exists_peps_hamiltonianZN`,
  `LGT.PlanarLinks.exists_peps_SU2` — compact QED, the `ℤ_N` theory and `SU(2)`.
-/

open ManyBody Matrix
open TNLean.PEPS.Approximation
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace PlanarLinks

variable {L : ℕ}

/-! ### The lattice -/

variable (L) in
/-- **The `L × L` square lattice in which every vertex carries a right and an upper link**, with the
end points of the links that leave the square added to the vertices. -/
def squareLinks : Lattice (Fin (L + 1) × Fin (L + 1)) (Link L) where
  src e := (e.1.1.castSucc, e.1.2.castSucc)
  dst e := if e.2 = 0 then (e.1.1.succ, e.1.2.castSucc) else (e.1.1.castSucc, e.1.2.succ)

theorem squareLinks_dst_zero (v : SquareLatticeVertex L L) :
    (squareLinks L).dst (v, 0) = (v.1.succ, v.2.castSucc) := by
  simp [squareLinks]

theorem squareLinks_dst_one (v : SquareLatticeVertex L L) :
    (squareLinks L).dst (v, 1) = (v.1.castSucc, v.2.succ) := by
  simp [squareLinks]

variable (L) in
/-- The lower left corners of the plaquettes. -/
abbrev Corner : Type := {v : SquareLatticeVertex L L // (v.1 : ℕ) + 1 < L ∧ (v.2 : ℕ) + 1 < L}

/-- The vertex to the right of a corner. -/
def Corner.right (p : Corner L) : SquareLatticeVertex L L := (⟨p.val.1 + 1, p.property.1⟩, p.val.2)

/-- The vertex above a corner. -/
def Corner.up (p : Corner L) : SquareLatticeVertex L L := (p.val.1, ⟨p.val.2 + 1, p.property.2⟩)

/-- **The plaquette at a corner**, along the lower and the right link and back along the upper and
the left link. -/
def plaquette (p : Corner L) :
    (squareLinks L).Path ((squareLinks L).src (p.val, 0)) ((squareLinks L).src (p.val, 0)) :=
  .forward (Λ := squareLinks L) (p.val, 0) <|
    Lattice.Path.cast (x := (squareLinks L).src (p.right, 1)) (by
      rw [squareLinks_dst_zero]; rfl) rfl <|
    .forward (Λ := squareLinks L) (p.right, 1) <|
    Lattice.Path.cast (x := (squareLinks L).dst (p.up, 0)) (by
      rw [squareLinks_dst_zero, squareLinks_dst_one]; rfl) rfl <|
    .backward (Λ := squareLinks L) (p.up, 0) <|
    Lattice.Path.cast (x := (squareLinks L).dst (p.val, 1)) (by
      rw [squareLinks_dst_one]; rfl) rfl <|
    .backward (Λ := squareLinks L) (p.val, 1) <| .nil _

theorem length_plaquette (p : Corner L) : (plaquette p).length = 4 := by
  simp [plaquette, Lattice.Path.length]

theorem links_plaquette (p : Corner L) :
    (plaquette p).links = {(p.val, 0), (p.right, 1), (p.up, 0), (p.val, 1)} := by
  simp [plaquette, Lattice.Path.links]

theorem mem_links_plaquette {p : Corner L} {e : Link L} : e ∈ (plaquette p).links ↔
    (e.2 = 0 ∧ (e.1.1 : ℕ) = p.val.1 ∧ ((e.1.2 : ℕ) = p.val.2 ∨ (e.1.2 : ℕ) = p.val.2 + 1)) ∨
      (e.2 = 1 ∧ (e.1.2 : ℕ) = p.val.2 ∧ ((e.1.1 : ℕ) = p.val.1 ∨ (e.1.1 : ℕ) = p.val.1 + 1)) := by
  rw [links_plaquette]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, Corner.right,
    Corner.up]
  tauto

theorem Corner.ext_val {p p' : Corner L} (h1 : (p.val.1 : ℕ) = p'.val.1)
    (h2 : (p.val.2 : ℕ) = p'.val.2) : p = p' :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Every link lies in at most two plaquettes. -/
theorem card_filter_mem_links_plaquette_le (e : Link L) :
    (Finset.univ.filter fun p ↦ e ∈ (plaquette p).links).card ≤ 2 := by
  refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset Bool))
    (fun p : Corner L ↦ decide (p.val = e.1))
    (fun _ _ ↦ Finset.mem_univ _) fun p hp p' hp' h ↦ ?_
  have h1 := mem_links_plaquette.1 (Finset.mem_filter.1 hp).2
  have h2 := mem_links_plaquette.1 (Finset.mem_filter.1 hp').2
  have h3 : p.val = e.1 ↔ p'.val = e.1 := by simpa using h
  simp only [Prod.ext_iff, Fin.ext_iff] at h1 h2 h3
  refine Corner.ext_val ?_ ?_ <;> omega

/-- The vertices of a plaquette, with the outgoing links that belong to it. -/
theorem mem_vertices_plaquette {p : Corner L} {u : SquareLatticeVertex L L} :
    rectangleSiteEquiv L L u ∈ vertices (plaquette p).links ↔
      u = p.val ∨ u = p.right ∨ u = p.up := by
  rw [vertices, links_plaquette]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
    EmbeddingLike.apply_eq_iff_eq]
  tauto

/-- The vertices determine the plaquette. -/
theorem vertices_plaquette_injective :
    Function.Injective fun p : Corner L ↦ vertices (plaquette p).links := by
  intro p p' h
  have h1 := (mem_vertices_plaquette (p := p) (u := p.val)).2 (Or.inl rfl)
  have h2 := (mem_vertices_plaquette (p := p') (u := p'.val)).2 (Or.inl rfl)
  rw [show vertices (plaquette p).links = vertices (plaquette p').links from h,
    mem_vertices_plaquette] at h1
  rw [← show vertices (plaquette p).links = vertices (plaquette p').links from h,
    mem_vertices_plaquette] at h2
  simp only [Prod.ext_iff, Fin.ext_iff, Corner.right, Corner.up] at h1 h2
  refine Corner.ext_val ?_ ?_ <;> omega

/-- The vertices of a plaquette are within distance two of each other. -/
theorem isAdmissibleSupport_plaquette (p : Corner L) :
    IsAdmissibleSupport (rectangularDomain L L) 2 (vertices (plaquette p).links) := by
  have hc : ∀ x ∈ vertices (plaquette p).links,
      ∃ w : (planeDomainGraph (rectangularDomain L L)).Walk x (rectangleSiteEquiv L L p.val),
        w.length ≤ 1 := by
    intro x hx
    obtain ⟨u, rfl⟩ := (rectangleSiteEquiv L L).surjective x
    rcases mem_vertices_plaquette.1 hx with rfl | rfl | rfl
    · exact ⟨.nil, Nat.zero_le 1⟩
    · have h : (planeDomainGraph (rectangularDomain L L)).Adj (rectangleSiteEquiv L L p.right)
          (rectangleSiteEquiv L L p.val) := by
        simp [planeDomainGraph, rectangleEmbedding, Corner.right]
      exact ⟨h.toWalk, by simp⟩
    · have h : (planeDomainGraph (rectangularDomain L L)).Adj (rectangleSiteEquiv L L p.up)
          (rectangleSiteEquiv L L p.val) := by
        simp [planeDomainGraph, rectangleEmbedding, Corner.up]
      exact ⟨h.toWalk, by simp⟩
  refine ⟨⟨_, mem_vertices_plaquette.2 (Or.inl rfl)⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨w, hw⟩ := hc x hx
  obtain ⟨w', hw'⟩ := hc y hy
  refine ⟨w.append w'.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
  omega

/-! ### Weak plaquette interactions -/

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The bound of the terms: the largest column sum of a plaquette term and the energies of a
link. -/
def termBound (f : K → ℝ) (v : ℝ) : ℝ := 1 + |v| + ∑ a, |f a|

/-- **A weak plaquette interaction has a gapped ground state** in the sense of
`LGT.PlanarLinks.IsGappedGroundState`: one-site energies on the links and a weak perturbation by
Hermitian terms on the plaquettes. -/
theorem exists_isGappedGroundState (o : K) (f : K → ℝ) {Δ v : ℝ} {k d : ℕ}
    (Φ : Interaction (fun _ : Link L ↦ K) fun p : Corner L ↦ (plaquette p).links)
    (hherm : ∀ p, (Φ.term p).IsHermitian)
    (h : ProductVacuum.IsWeakPerturbation (fun _ ↦ o) (fun _ ↦ f) Φ Δ v k d) :
    ∃ E₀ χ, IsGappedGroundState 2 3 (termBound f v) (Δ - 2 * Real.exp 1 * v * d)
      (Matrix.diagonal (fun x ↦ (ProductVacuum.energy (fun _ : Link L ↦ f) x : ℂ)) + Φ.hamiltonian)
      E₀ χ := by
  classical
  have hsum : 0 ≤ ∑ a, |f a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- The terms of the links and of the plaquettes.
  let S : Link L ⊕ Corner L → Finset (Link L) := Sum.elim (fun e ↦ {e}) fun p ↦ (plaquette p).links
  let Ψ : Interaction (fun _ : Link L ↦ K) S :=
    { term := Sum.elim (fun e ↦ Matrix.diagonal fun x ↦ (f (x e) : ℂ)) Φ.term
      mem := by
        rintro (e | p)
        · exact diagonal_mem_supportedOperators fun x y hxy ↦ by
            rw [hxy e (Finset.mem_singleton_self e)]
        · exact Φ.mem p }
  have hdiag : ∀ e, (Matrix.diagonal fun x : Config (fun _ : Link L ↦ K) ↦
      (f (x e) : ℂ)).IsHermitian := fun e ↦
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ Complex.conj_ofReal _)
  have hH : Ψ.hamiltonian = Matrix.diagonal (fun x ↦
      (ProductVacuum.energy (fun _ : Link L ↦ f) x : ℂ)) + Φ.hamiltonian := by
    rw [LocalInteraction.hamiltonian, Fintype.sum_sum_type]
    congr 1
    ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · simp [Ψ, hxy, ProductVacuum.energy]
    · simp [Ψ, hxy]
  have hΨ : ∀ i, (Ψ.term i).IsHermitian := by
    rintro (e | p)
    exacts [hdiag e, hherm p]
  have hHherm : (Matrix.diagonal (fun x ↦ (ProductVacuum.energy (fun _ : Link L ↦ f) x : ℂ)) +
      Φ.hamiltonian).IsHermitian := by
    rw [← hH, LocalInteraction.hamiltonian, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hΨ i
  obtain ⟨E₀, ψ, hψ⟩ := h.exists_isDressedVacuum (Q := ℤ) (q := fun _ ↦ 0)
    (fun _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  obtain ⟨hgap, hspan⟩ := hψ.isGapped hHherm
  have h0 : ‖WithLp.toLp 2 ψ‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hψ.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  have hr0 : ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero h0)
  refine ⟨E₀.re, ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 ψ,
    ⟨_, inferInstance, S, Ψ, ?_, fun T ↦ ?_, hΨ, ?_, hH⟩, ?_, hgap, ?_⟩
  · rintro (e | p)
    · have h1 : vertices ({e} : Finset (Link L)) = {rectangleSiteEquiv L L e.1} := by
        rw [vertices, Finset.image_singleton]
      change IsAdmissibleSupport _ 2 (vertices {e})
      rw [h1]
      exact isAdmissibleSupport_singleton _ _ _
    · exact isAdmissibleSupport_plaquette p
  · -- At most two links and one plaquette have the same vertices.
    rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
    have h1 : (Finset.univ.filter fun e : Link L ↦ vertices (S (Sum.inl e)) = T).card ≤ 2 := by
      refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2)))
        (fun e : Link L ↦ e.2) (fun _ _ ↦ Finset.mem_univ _)
        fun e he e' he' h2 ↦ ?_
      have h3 := (Finset.mem_filter.1 he).2.trans (Finset.mem_filter.1 he').2.symm
      simp only [S, Sum.elim_inl, vertices, Finset.image_singleton, Finset.singleton_inj,
        EmbeddingLike.apply_eq_iff_eq] at h3
      exact Prod.ext h3 h2
    have h2 : (Finset.univ.filter fun p : Corner L ↦ vertices (S (Sum.inr p)) = T).card ≤ 1 :=
      Finset.card_le_one.2 fun p hp p' hp' ↦ vertices_plaquette_injective
        ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)
    omega
  · rintro (e | p)
    · change ‖Matrix.diagonal fun x : Config (fun _ : Link L ↦ K) ↦ (f (x e) : ℂ)‖ ≤ _
      rw [l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by unfold termBound; positivity)).2 fun x ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 := Finset.single_le_sum (f := fun a ↦ |f a|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (x e))
      have h2 := abs_nonneg v
      unfold termBound
      linarith
    · have h1 := (hherm p).l2_opNorm_le_of_sum_norm_le h.nonneg (h.column_sum_le p)
      have h2 := le_abs_self v
      change ‖Φ.term p‖ ≤ _
      unfold termBound
      linarith
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [hspan, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr0)]

/-- **A unique gapped ground state approximated by PEPS**: the matrix `H` of a theory on the links
of the `L × L` lattice has a unique ground state with gap at least `δ`, within `1/L`, up to a phase,
of the normalized vector of a projected entangled pair state with bond dimensions at most
`C L^c`. -/
def HasPEPSGroundState (δ C c : ℝ)
    (H : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ) : Prop :=
  ∃ (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ K)), ‖χ‖ = 1 ∧ IsGapped H E₀ δ ∧
    groundSpace H E₀ = Submodule.span ℂ {χ} ∧
    HasPEPSApproximation C c L (Fintype.card K ^ 2) (blockVector χ)

/-- **Weak plaquette interactions on the square lattice are approximated by PEPS.** The energies `f`
of the states of a link, the bound `v` of the column sums and the numbers `k` and `d` are fixed; the
constants `C` and `c` depend on them, and on the number of states of a link, and not on the size of
the lattice. -/
theorem exists_peps_of_weakPerturbation (hK : 2 ≤ Fintype.card K) (o : K) (f : K → ℝ) {Δ v : ℝ}
    {k d : ℕ} (hδ : 0 < Δ - 2 * Real.exp 1 * v * d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      ∀ Φ : Interaction (fun _ : Link L ↦ K) fun p : Corner L ↦ (plaquette p).links,
        (∀ p, (Φ.term p).IsHermitian) →
        ProductVacuum.IsWeakPerturbation (fun _ ↦ o) (fun _ ↦ f) Φ Δ v k d →
        HasPEPSGroundState (Δ - 2 * Real.exp 1 * v * d) C c (Matrix.diagonal (fun x ↦
          (ProductVacuum.energy (fun _ : Link L ↦ f) x : ℂ)) + Φ.hamiltonian) := by
  have hJ : 0 < termBound f v := by
    have : 0 ≤ ∑ a, |f a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    unfold termBound
    positivity
  obtain ⟨C, c, hC, hc, h⟩ := exists_peps_of_gapped K hK (R := 2) (m := 3) one_le_two
    (by norm_num) hJ hδ
  refine ⟨C, c, hC, hc, fun L hL Φ hherm hw ↦ ?_⟩
  obtain ⟨E₀, χ, hχ⟩ := exists_isGappedGroundState o f Φ hherm hw
  exact ⟨E₀, χ, hχ.norm_eq_one, hχ.isGapped, hχ.groundSpace_eq, h L hL _ E₀ χ hχ⟩

/-! ### Compact QED, the `ℤ_N` theory and `SU(2)` -/

section Models

open LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling

variable (L) in
/-- The plaquettes of the square lattice, as closed paths. -/
def plaquettes (p : Corner L) :
    Σ x : Fin (L + 1) × Fin (L + 1), (squareLinks L).Path x x := ⟨_, plaquette p⟩

theorem card_links_plaquette_le (p : Corner L) : (plaquette p).links.card ≤ 4 :=
  (plaquette p).card_links_le_length.trans (length_plaquette p).le

/-- A truncated abelian theory on the square lattice: see
`LGT.StrongCoupling.exists_isWeakPerturbation_plaquettes`. -/
theorem exists_peps_abelian {F : Type} [AddCommGroup F] [DecidableEq F] {A : Finset F} (h0 : 0 ∈ A)
    (hA : 2 ≤ A.card) {c : ℝ} {f : F → ℝ} {Δ : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ a ∈ A, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ) (hstrong : 40 * Real.exp 1 * |c| ≤ Δ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ L : ℕ, 2 ≤ L →
      ∀ (w : Corner L → Link L → F) (T : Module.End ℂ ((Link L → F) →₀ ℂ)),
        (∀ p, ∀ e ∉ (plaquette p).links, w p e = 0) →
        T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
          ∑ p, (c : ℂ) • (raise (w p) + lower (w p)) →
        HasPEPSGroundState (Δ - 8 * Real.exp 1 * |c|) C b (configMatrix A T) := by
  have hδ : Δ - 2 * Real.exp 1 * (2 * |c|) * ((2 : ℕ) : ℝ) = Δ - 8 * Real.exp 1 * |c| := by
    push_cast; ring
  have he : 0 ≤ Real.exp 1 * |c| := by positivity
  obtain ⟨C, b, hC, hb, h⟩ := exists_peps_of_weakPerturbation (K := A) (by simpa using hA)
    ⟨0, h0⟩ (fun a ↦ f a) (Δ := Δ) (v := 2 * |c|) (k := 4) (d := 2) (by rw [hδ]; linarith)
  refine ⟨C, b, hC, hb, fun L hL w T hw hT ↦ ?_⟩
  obtain ⟨Φ, h1, h2, h3⟩ := exists_isWeakPerturbation_plaquettes h0 hT hf0 hf hΔ hw
    (k := 4) (d := 2) card_links_plaquette_le (by norm_num) card_filter_mem_links_plaquette_le
    (by push_cast; linarith)
  have h4 := h L hL Φ h1 h2
  rwa [h3, hδ] at h4

/-- **Compact QED on the square lattice at strong coupling is approximated by PEPS**, with the
fluxes cut off at `|l_e| ≤ M`, `M ≥ 1`: if `40 e ≤ g⁴`, there are `C, c > 0`, depending on `g` and
`M`, such that for every `L ≥ 2` the Kogut–Susskind Hamiltonian on the `L × L` lattice has a unique
ground state, with gap at least `g²/2 - 4 e/g²`, within `1/L` of a projected entangled pair state of
bond dimension at most `C L^c`. -/
theorem exists_peps_hamiltonianKS {g : ℝ} (hg : g ≠ 0) (hstrong : 40 * Real.exp 1 ≤ g ^ 4) {M : ℕ}
    (hM : 1 ≤ M) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      HasPEPSGroundState (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) C c
        (configMatrix (Finset.Icc (-(M : ℤ)) M)
          (hamiltonianKS (squareLinks L) (plaquettes L) g)) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(-((g ^ 2)⁻¹ / 2) : ℝ)| = (g ^ 2)⁻¹ / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hδ : g ^ 2 / 2 - 8 * Real.exp 1 * |(-((g ^ 2)⁻¹ / 2) : ℝ)| =
      g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2 := by
    rw [habs]
    field_simp
    ring
  have hel : ∀ a ∈ Finset.Icc (-(M : ℤ)) M, a ≠ 0 → g ^ 2 / 2 ≤ g ^ 2 / 2 * (a : ℝ) ^ 2 := by
    intro a _ ha
    have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs ha)
    nlinarith
  have hs : 40 * Real.exp 1 * |(-((g ^ 2)⁻¹ / 2) : ℝ)| ≤ g ^ 2 / 2 := by
    rw [habs]
    have h1 : 40 * Real.exp 1 * ((g ^ 2)⁻¹ / 2) = 40 * Real.exp 1 / (2 * g ^ 2) := by
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    refine hstrong.trans (le_of_eq ?_)
    ring
  obtain ⟨C, c, hC, hc, h⟩ := exists_peps_abelian (A := Finset.Icc (-(M : ℤ)) M)
    (c := -((g ^ 2)⁻¹ / 2)) (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (Δ := g ^ 2 / 2) (by simp)
    (by rw [Int.card_Icc]; omega) (by simp) hel (by positivity) hs
  refine ⟨C, c, hC, hc, fun L hL ↦ ?_⟩
  rw [← hδ]
  refine h L hL (fun p ↦ (plaquette p).flow) _
    (fun p e he ↦ (plaquette p).flow_eq_zero_of_notMem_links he) ?_
  rw [hamiltonianKS_eq, ← diagEnd_const_mul]
  simp only [plaquettes, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_pow,
    Complex.ofReal_intCast]

/-- A constant added to the Hamiltonian changes neither the ground state nor the gap. -/
theorem HasPEPSGroundState.of_add_smul_one {K : Type} [Fintype K] [DecidableEq K] {δ C c a : ℝ}
    {H : Matrix (Config fun _ : Link L ↦ K) (Config fun _ : Link L ↦ K) ℂ}
    (h : HasPEPSGroundState δ C c (H + (a : ℂ) • 1)) : HasPEPSGroundState δ C c H := by
  obtain ⟨E₀, χ, h1, h2, h3, h4⟩ := h
  have hH : H + (a : ℂ) • 1 - (a : ℂ) • 1 = H := add_sub_cancel_right _ _
  have hg := groundSpace_sub_smul_one (H + (a : ℂ) • 1) a E₀
  have hG := h2.sub_smul_one a
  rw [hH] at hg hG
  exact ⟨E₀ - a, χ, h1, hG, hg.trans h3, h4⟩

/-- **The `ℤ_N` theory on the square lattice at strong coupling is approximated by PEPS**, `N ≥ 2`,
with no truncation: if `20 e |β| ≤ λ (1 - cos(2π/N))` and `λ > 0`, there are `C, c > 0`, depending
on `N` and the couplings, such that for every `L ≥ 2` the Hamiltonian on the `L × L` lattice has a
unique ground state, with a gap, within `1/L` of a projected entangled pair state of bond dimension
at most `C L^c`. -/
theorem exists_peps_hamiltonianZN {N : ℕ} [NeZero N] (hN : 2 ≤ N) {lam β : ℝ} (hlam : 0 < lam)
    (hstrong : 20 * Real.exp 1 * |β| ≤ lam * (1 - Real.cos (2 * Real.pi / N))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      HasPEPSGroundState (lam * (1 - Real.cos (2 * Real.pi / N)) - 4 * Real.exp 1 * |β|) C c
        (configMatrix Finset.univ (hamiltonianZN (squareLinks L) (plaquettes L) N lam β)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have habs : |(-(β / 2) : ℝ)| = |β| / 2 := by rw [abs_neg, abs_div, abs_two]
  have hcos : 0 < lam * (1 - Real.cos (2 * Real.pi / N)) := by
    have h : Real.cos (2 * Real.pi / N) < Real.cos 0 := by
      refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    rw [Real.cos_zero] at h
    exact mul_pos hlam (by linarith)
  have hδ : lam * (1 - Real.cos (2 * Real.pi / N)) - 8 * Real.exp 1 * |(-(β / 2) : ℝ)| =
      lam * (1 - Real.cos (2 * Real.pi / N)) - 4 * Real.exp 1 * |β| := by
    rw [habs]
    ring
  obtain ⟨C, c, hC, hc, h⟩ := exists_peps_abelian (A := (Finset.univ : Finset (ZMod N)))
    (c := -(β / 2)) (f := fun a : ZMod N ↦ lam * (1 - Real.cos (2 * Real.pi / N * a.val)))
    (Δ := lam * (1 - Real.cos (2 * Real.pi / N))) (Finset.mem_univ _)
    (by rwa [Finset.card_univ, ZMod.card]) (by simp)
    (fun a _ ha ↦ mul_le_mul_of_nonneg_left (by linarith [cos_val_le ha]) hlam.le) hcos
    (by rw [habs]; linarith)
  refine ⟨C, c, hC, hc, fun L hL ↦ HasPEPSGroundState.of_add_smul_one
    (a := lam * Fintype.card (Link L)) ?_⟩
  rw [← configMatrix_add_smul_one, ← hδ]
  refine h L hL (fun p ↦ reduce (Link L) N (plaquette p).flow) _
    (fun p e he ↦ by simp [(plaquette p).flow_eq_zero_of_notMem_links he]) ?_
  rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one]
  simp only [Finset.mul_sum, plaquettes]

/-- **`SU(2)` lattice gauge theory on the square lattice at strong coupling is approximated by
PEPS**, with the spins cut off at `j ≤ N/2`, `N ≥ 1`: if `40 e |β| (5/2)⁴ ≤ (3/8) g²`, there are
`C, c > 0`, depending on `g²`, `β` and `N`, such that for every `L ≥ 2` the Hamiltonian
`(g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` on the `L × L` lattice has a unique ground
state, with a gap, within `1/L` of a projected entangled pair state of bond dimension at most
`C L^c`. -/
theorem exists_peps_SU2 {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ g, (D g).det = 1) {N : ℕ} (hN : 1 ≤ N) {g2 β : ℝ} (hg : 0 < g2)
    (hstrong : 40 * Real.exp 1 * |β| * (5 / 2) ^ 4 ≤ g2 / 2 * (3 / 4)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 2 ≤ L →
      HasPEPSGroundState (g2 / 2 * (3 / 4) - 8 * Real.exp 1 * |β| * (5 / 2) ^ 4) C c
        (SU2Lattice.Untruncated.hamiltonianMatrix D hD (squareLinks L) N (plaquettes L) g2 β) := by
  have hδ : g2 / 2 * (3 / 4) - 2 * Real.exp 1 * (2 * |β| * (5 / 2) ^ 4) * ((2 : ℕ) : ℝ) =
      g2 / 2 * (3 / 4) - 8 * Real.exp 1 * |β| * (5 / 2) ^ 4 := by
    push_cast; ring
  have he : 0 ≤ Real.exp 1 * |β| * (5 / 2) ^ 4 := by positivity
  have hcard : 2 ≤ Fintype.card (SU2Lattice.Untruncated.TruncatedLabel N) := by
    refine Fintype.one_lt_card_iff.2 ⟨⟨⟨0, by omega⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩,
      ⟨⟨1, by omega⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, fun h ↦ ?_⟩
    simpa using congrArg (fun a : SU2Lattice.Untruncated.TruncatedLabel N ↦ (a.1 : ℕ)) h
  obtain ⟨C, c, hC, hc, h⟩ := exists_peps_of_weakPerturbation hcard
    (SU2Lattice.Untruncated.zeroFlux Unit N ()) (fun a ↦ SU2Lattice.Untruncated.realCasimir g2 a.1)
    (Δ := g2 / 2 * (3 / 4)) (v := 2 * |β| * (5 / 2) ^ 4) (k := 4) (d := 2)
    (by rw [hδ]; nlinarith)
  refine ⟨C, c, hC, hc, fun L hL ↦ ?_⟩
  have hA := SU2Lattice.Untruncated.isLoopFamily_truncatedLoop D hD (squareLinks L) N
  have hw := hA.isWeakPerturbation (plaq := plaquettes L) (g2 := g2) (β := β) (k := 4) (d := 2) hg
    (fun p ↦ by rw [show (plaquettes L p).2.length = 4 from length_plaquette p]; norm_num)
    (fun p ↦ (length_plaquette p).le) (by norm_num) card_filter_mem_links_plaquette_le
    (by push_cast; linarith)
  have h1 := h L hL (hA.interaction (plaquettes L) β) (fun p ↦ ?_) hw
  · rw [hδ] at h1
    exact h1
  · unfold SU2Lattice.Untruncated.IsLoopFamily.interaction
    dsimp only
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      ← hA.conjTranspose_eq, Matrix.conjTranspose_conjTranspose, add_comm]
    exact congrArg (· • _) (Complex.conj_ofReal β)

end Models

end PlanarLinks

end LGT

end
