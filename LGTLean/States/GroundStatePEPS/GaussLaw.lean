/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.States.GroundStatePEPS.Grid
import LGTLean.States.GroundStatePEPS.LocalConstraint
import TNLean.PEPS.Tensor.SquareLattice.Basic

/-!
# Gauss' law on projected entangled pair states

The links of the square `{0, …, L - 1}²` are its edges (`LGT.GroundStatePEPS.linkEdgeEquiv`). Every
vertex carries the variables of the link to its right and of the link above it
(`LGT.GroundStatePEPS.linkPos`), and a state of the links is a projected entangled pair state if it
is one for this distribution of the links, with the edges of the square as bonds
(`LGT.GroundStatePEPS.IsLinkPEPS`).

Let the variables of the links have values in a finite set `B` of electric fluxes. The flux on a
link is known at the vertex where the link starts; if the bond hands it over to the other end,
Gauss' law becomes a condition at every vertex on the variables of the vertex and on the labels of
its bonds (`LGT.GroundStatePEPS.IsLocalGauss`, `LGT.GroundStatePEPS.forall_isLocalGauss_iff`).
Hence the projection of a projected entangled pair state to Gauss' law, with any static charges, is
a projected entangled pair state with `|B|` times the bond dimension. If a state `Ω` with Gauss' law
has an approximation of bond dimension `C L^c` with the error `1/L`, it has one that satisfies
Gauss' law exactly, of bond dimension `|B| C L^c` and with the error `2/L`
(`LGT.GroundStatePEPS.exists_isLinkPEPS_of_gauss`).
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation

noncomputable section

namespace LGT

namespace GroundStatePEPS

/-! ### The links of the square at the vertices of the grid -/

section Links

variable {L : ℕ}

/-- A vertex of the hypercubic lattice in two dimensions as a vertex of the square. -/
def vertexEquiv (L : ℕ) : (Fin 2 → Fin L) ≃ SquareLatticeVertex L L := finTwoArrowEquiv (Fin L)

theorem vertexEquiv_apply (x : Fin 2 → Fin L) : vertexEquiv L x = (x 0, x 1) := rfl

/-- **A link sits at the vertex where it starts**: every vertex has the link to its right and the
link above it. -/
def linkPos (L : ℕ) : HypercubicOpenLink L 2 ↪ SquareLatticeVertex L L × Fin 2 where
  toFun e := (vertexEquiv L e.1.1, e.1.2)
  inj' _ _ h := Subtype.ext (Prod.ext ((vertexEquiv L).injective (Prod.ext_iff.1 h).1)
    (Prod.ext_iff.1 h).2)

theorem vertexEquiv_step_zero (x : Fin 2 → Fin L) (h : (x 0 : ℕ) + 1 < L) :
    vertexEquiv L (hypercubicOpenStep x 0 h) = (⟨x 0 + 1, h⟩, x 1) := by
  exact Prod.ext (Fin.ext (hypercubicOpenStep_self x 0 h))
    (hypercubicOpenStep_of_ne x h (show (1 : Fin 2) ≠ 0 by decide))

theorem vertexEquiv_step_one (x : Fin 2 → Fin L) (h : (x 1 : ℕ) + 1 < L) :
    vertexEquiv L (hypercubicOpenStep x 1 h) = (x 0, ⟨x 1 + 1, h⟩) := by
  exact Prod.ext (hypercubicOpenStep_of_ne x h (show (0 : Fin 2) ≠ 1 by decide))
    (Fin.ext (hypercubicOpenStep_self x 1 h))

/-- The link as an edge of the square. -/
def linkEdge (e : HypercubicOpenLink L 2) : Edge (squareLatticeGraph L L) :=
  ⟨(vertexEquiv L e.1.1, vertexEquiv L (hypercubicOpenStep e.1.1 e.1.2 e.2)), by
    obtain ⟨⟨x, μ⟩, h⟩ := e
    dsimp only at h ⊢
    fin_cases μ
    · have h1 := vertexEquiv_step_zero x h
      refine ⟨Prod.Lex.toLex_lt_toLex.2 (Or.inl (Fin.lt_def.2 ?_)), Or.inl ⟨?_, Or.inl ?_⟩⟩
      · exact (Nat.lt_succ_self _).trans_eq (congrArg (fun p ↦ (p.1 : ℕ)) h1).symm
      · exact (congrArg Prod.snd h1).symm
      · exact (congrArg (fun p ↦ (p.1 : ℕ)) h1).symm
    · have h1 := vertexEquiv_step_one x h
      refine ⟨Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨?_, Fin.lt_def.2 ?_⟩), Or.inr ⟨?_, Or.inl ?_⟩⟩
      · exact (congrArg Prod.fst h1).symm
      · exact (Nat.lt_succ_self _).trans_eq (congrArg (fun p ↦ (p.2 : ℕ)) h1).symm
      · exact (congrArg Prod.fst h1).symm
      · exact (congrArg (fun p ↦ (p.2 : ℕ)) h1).symm⟩

theorem linkEdge_bijective : Function.Bijective (linkEdge (L := L)) := by
  constructor
  · intro e e' h
    have h1 := congrArg Subtype.val h
    have h2 := (vertexEquiv L).injective (congrArg Prod.fst h1)
    have h3 := (vertexEquiv L).injective (congrArg Prod.snd h1)
    refine eq_of_hypercubicOpen_pair_eq (e := e) (e' := e') ?_
    exact congrArg₂ (fun a b ↦ ({a, b} : Set (Fin 2 → Fin L))) h2 h3
  · rintro ⟨⟨⟨a, b⟩, ⟨a', b'⟩⟩, hlt, hadj⟩
    have hlt' := Prod.Lex.toLex_lt_toLex.1 hlt
    simp only [Fin.lt_def] at hlt'
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      subst h1
      have h3 : (a : ℕ) + 1 = a' := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      refine ⟨⟨(![a, b], 0), by change (a : ℕ) + 1 < L; have := a'.2; omega⟩, Subtype.ext ?_⟩
      refine Prod.ext rfl ?_
      change vertexEquiv L (hypercubicOpenStep ![a, b] 0 _) = _
      rw [vertexEquiv_step_zero]
      exact Prod.ext (Fin.ext h3) rfl
    · dsimp only at h1 h2
      subst h1
      have h3 : (b : ℕ) + 1 = b' := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      refine ⟨⟨(![a, b], 1), by change (b : ℕ) + 1 < L; have := b'.2; omega⟩, Subtype.ext ?_⟩
      refine Prod.ext rfl ?_
      change vertexEquiv L (hypercubicOpenStep ![a, b] 1 _) = _
      rw [vertexEquiv_step_one]
      exact Prod.ext rfl (Fin.ext h3)

/-- **The links are the edges of the square.** -/
def linkEdgeEquiv (L : ℕ) : HypercubicOpenLink L 2 ≃ Edge (squareLatticeGraph L L) :=
  Equiv.ofBijective linkEdge linkEdge_bijective

end Links

/-! ### The projection to Gauss' law -/

section Gauss

variable {L q : ℕ} {B G : Type*} [Fintype B] [DecidableEq B] [AddCommGroup G] [DecidableEq G]
  (σ : Fin q ≃ (Fin 2 → B)) (b₀ : B) (val : B → G) (s : (Fin 2 → Fin L) → G)

/-- The label of an edge: the flux on the link, which is stored at the first end of the edge. -/
def fluxLabel (e : Edge (squareLatticeGraph L L)) (p : Fin q) : Fin (Fintype.card B) :=
  Fintype.equivFin B (σ p ((linkEdgeEquiv L).symm e).1.2)

/-- **The local form of Gauss' law** at the vertex `v`: the flux of the links that start at `v`,
stored at `v`, minus the flux of the links that end at `v`, read from the labels of the edges, is
the static charge; the unused levels at the boundary have the value `b₀`. -/
def IsLocalGauss (v : SquareLatticeVertex L L)
    (μ : IncidentEdge (squareLatticeGraph L L) v → Fin (Fintype.card B)) (p : Fin q) : Prop :=
  (∀ a, (¬∃ e, linkPos L e = (v, a)) → σ p a = b₀) ∧
    ∑ a, val (σ p a) -
      (∑ ie, if ie.1.1.2 = v then val ((Fintype.equivFin B).symm (μ ie)) else 0) =
        s ((vertexEquiv L).symm v)

omit [DecidableEq B] in
/-- The flux on a link as the label of its edge. -/
theorem edgeLabel_fluxLabel (c : Config (Qudits (SquareLatticeVertex L L) q))
    (e : HypercubicOpenLink L 2) :
    (Fintype.equivFin B).symm (edgeLabel (fluxLabel σ) c (linkEdgeEquiv L e)) =
      (gridEquiv (linkPos L) σ c).1 e := by
  rw [edgeLabel, fluxLabel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

omit [DecidableEq B] [DecidableEq G] in
variable {b₀ val} in
/-- **Gauss' law on the grid** is the local law at every vertex. -/
theorem forall_isLocalGauss_iff (hb : val b₀ = 0) (c : Config (Qudits (SquareLatticeVertex L L) q))
: (∀ v, IsLocalGauss σ b₀ val s v (fun ie ↦ edgeLabel (fluxLabel σ) c ie.1) (c v)) ↔
      ((gridEquiv (linkPos L) σ c).2 = fun _ ↦ b₀) ∧
        ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val ((gridEquiv (linkPos L) σ c).1 e)) v =
          s v := by
  have h1 : (∀ v a, (¬∃ e, linkPos L e = (v, a)) → σ (c v) a = b₀) ↔
      ((gridEquiv (linkPos L) σ c).2 = fun _ ↦ b₀) :=
    ⟨fun h ↦ funext fun s ↦ h s.1.1 s.1.2 s.2, fun h v a ha ↦ congrFun h ⟨(v, a), ha⟩⟩
  simp only [IsLocalGauss, forall_and, h1]
  refine and_congr_right fun h2 ↦ ?_
  rw [← (vertexEquiv L).forall_congr_right]
  refine forall_congr' fun v ↦ ?_
  rw [Equiv.symm_apply_apply, Lattice.divergence]
  -- the links that start at `v`
  have h3 : ∑ a, val (σ (c (vertexEquiv L v)) a) =
      ∑ e, if (hypercubicOpen L 2).src e = v then val ((gridEquiv (linkPos L) σ c).1 e) else 0 := by
    rw [← sum_filter]
    refine (sum_of_injOn (fun e : HypercubicOpenLink L 2 ↦ e.1.2) (fun e he e' he' h ↦ ?_)
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun a _ ha ↦ ?_) fun e he ↦ ?_).symm
    · exact Subtype.ext (Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm) h)
    · rw [h1.2 h2 _ a fun ⟨e, he⟩ ↦ ha ⟨e, mem_coe.2 (mem_filter.2 ⟨mem_univ e,
        (vertexEquiv L).injective (congrArg Prod.fst he)⟩), congrArg Prod.snd he⟩, hb]
    · have h4 : e.1.1 = v := (mem_filter.1 he).2
      rw [← h4]
      rfl
  -- the links that end at `v`
  have h4 : (∑ ie : IncidentEdge (squareLatticeGraph L L) (vertexEquiv L v),
      if ie.1.1.2 = vertexEquiv L v then
        val ((Fintype.equivFin B).symm (edgeLabel (fluxLabel σ) c ie.1)) else 0) =
      ∑ e, if (hypercubicOpen L 2).dst e = v then val ((gridEquiv (linkPos L) σ c).1 e) else 0 := by
    have h5 : ∀ e, (if (hypercubicOpen L 2).dst e = v then
        val ((gridEquiv (linkPos L) σ c).1 e) else 0) =
        if (linkEdgeEquiv L e).1.2 = vertexEquiv L v then
          val ((Fintype.equivFin B).symm (edgeLabel (fluxLabel σ) c (linkEdgeEquiv L e))) else 0 :=
      fun e ↦ by
        rw [edgeLabel_fluxLabel]
        exact if_congr (vertexEquiv L).injective.eq_iff.symm rfl rfl
    rw [sum_congr rfl fun e _ ↦ h5 e, (linkEdgeEquiv L).sum_comp fun e ↦
      if e.1.2 = vertexEquiv L v then
        val ((Fintype.equivFin B).symm (edgeLabel (fluxLabel σ) c e)) else 0]
    refine sum_of_injOn (fun ie ↦ ie.1) Subtype.val_injective.injOn
      (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun e _ he ↦ ite_eq_right fun h6 ↦ he ⟨⟨e, Or.inr h6⟩,
      mem_coe.2 (mem_univ _), rfl⟩) fun _ _ ↦ rfl
  rw [h3, h4]

open Classical in
/-- The norm of the restriction of a vector to a set of configurations. -/
theorem norm_restrict_le {X : Type*} [Fintype X] (Q : X → Prop) (u : EuclideanSpace ℂ X) :
    ‖(WithLp.toLp 2 fun x ↦ if Q x then u x else 0 : EuclideanSpace ℂ X)‖ ≤ ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun x _ ↦ ?_)
  change ‖if Q x then u x else 0‖ ^ 2 ≤ _
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    positivity

/-- **The projection of an approximation to a set of configurations.** If a unit vector `Ω`
vanishes outside the set `Q` and the vector `u`, normalized and up to a phase, is within `δ ≤ 1/2`
of it, then a multiple of the restriction of `u` to `Q` is a unit vector within `2 δ` of `Ω`. -/
theorem exists_restrict_norm_sub_le {X : Type*} [Fintype X] (Q : X → Prop)
    {Ω u : EuclideanSpace ℂ X} (hΩ : ‖Ω‖ = 1) (hQ : ∀ x, Ω x ≠ 0 → Q x) (hu : u ≠ 0) {δ θ : ℝ}
    (hδ : δ ≤ 1 / 2)
    (h : ‖(((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω‖ ≤ δ) :
    ∃ (r : ℂ) (ψ : EuclideanSpace ℂ X), ‖ψ‖ = 1 ∧ ‖ψ - Ω‖ ≤ 2 * δ ∧
      (∀ x, Q x → ψ x = r * u x) ∧ ∀ x, ¬Q x → ψ x = 0 := by
  classical
  let P : EuclideanSpace ℂ X → EuclideanSpace ℂ X :=
    fun u ↦ WithLp.toLp 2 fun c ↦ if Q c then u c else 0
  have hPΩ : P Ω = Ω := by
    ext c
    refine ite_eq_left_iff.2 fun h1 ↦ ?_
    by_contra h2
    exact h1 (hQ c (Ne.symm h2))
  have hPsub (u w) : P (u - w) = P u - P w := by
    ext c
    change (if Q c then u c - w c else 0) = (if Q c then u c else 0) - if Q c then w c else 0
    split_ifs
    exacts [rfl, (sub_zero _).symm]
  have hP (u) : ‖P u‖ ≤ ‖u‖ := norm_restrict_le Q u
  set a : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * ((‖u‖⁻¹ : ℝ) : ℂ) with ha
  set φ := a • u with hφ
  have h1 : ‖φ - Ω‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) h
    have h2 : φ - Ω = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
        ((((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω) := by
      rw [smul_sub, smul_smul, smul_smul, ← Complex.exp_add, hφ, ha]
      push_cast
      rw [show -(θ : ℂ) * Complex.I + θ * Complex.I = 0 by ring, Complex.exp_zero, one_smul]
    rw [h2, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖φ‖ = 1 := by
    rw [hφ, norm_smul, ha, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have h3 : ‖P φ - Ω‖ ≤ δ := by
    have h4 := (hP (φ - Ω)).trans h1
    rwa [hPsub, hPΩ] at h4
  have h5 : ‖P φ‖ ≤ 1 := (hP φ).trans_eq h2
  have h6 : 1 - δ ≤ ‖P φ‖ := by
    have := norm_sub_norm_le Ω (P φ)
    rw [norm_sub_rev, hΩ] at this
    linarith
  have h7 : 0 < ‖P φ‖ := by linarith
  set b : ℂ := ((‖P φ‖⁻¹ : ℝ) : ℂ) with hb
  refine ⟨b * a, b • P φ, ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [norm_smul, hb, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h7.ne']
  · -- normalization changes the vector by at most `δ`
    have h10 : ‖b • P φ - P φ‖ ≤ δ := by
      have h11 : b • P φ - P φ = (b - 1) • P φ := by rw [sub_smul, one_smul]
      rw [h11, norm_smul, hb, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ((one_le_inv₀ h7).2 h5)), sub_mul,
        inv_mul_cancel₀ h7.ne', one_mul]
      linarith
    have h12 := norm_add_le (b • P φ - P φ) (P φ - Ω)
    rw [sub_add_sub_cancel] at h12
    linarith
  · exact (congrArg (b * ·) (ite_eq_left hc)).trans (mul_assoc _ _ _).symm
  · exact (congrArg (b * ·) (ite_eq_right hc)).trans (mul_zero b)

/-- **A state of the links that is a projected entangled pair state** of bond dimension at most
`D`: the vertices of the square carry the link to the right and the link above (`σ` numbers the
pairs of their values, and the value is `b₀` where the link is missing at the boundary), the bonds
are the edges of the square. -/
def IsLinkPEPS (D : ℝ) (Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)) : Prop :=
  ∃ (q : ℕ) (σ : Fin q ≃ (Fin 2 → B)) (A : Tensor (squareLatticeGraph L L) q),
    (∀ e, 0 < A.bondDim e ∧ (A.bondDim e : ℝ) ≤ D) ∧
      ∀ c, stateCoeff A c = gridState (linkPos L) σ b₀ Ψ c

omit [DecidableEq G] in
variable {b₀ val s} in
/-- **The projection of a projected entangled pair state to Gauss' law.** Let `Ω` be a unit vector
that obeys Gauss' law, and let it have an approximation by a projected entangled pair state of bond
dimension `C L^c` with the error `1/L`. Then there is a unit vector within `2/L` of `Ω` that obeys
Gauss' law exactly and is a projected entangled pair state of bond dimension `|B| C L^c`. -/
theorem exists_isLinkPEPS_of_gauss (hb : val b₀ = 0) (hL : 2 ≤ L) {C c : ℝ}
    {Ω : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B)} (hΩ : ‖Ω‖ = 1)
    (hs : ∀ l, Ω l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v)
    (h : HasPEPSApproximation C c L q (gridState (linkPos L) σ b₀ Ω)) :
    ∃ Ψ : EuclideanSpace ℂ (HypercubicOpenLink L 2 → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
      (∀ l, Ψ l ≠ 0 → ∀ v, (hypercubicOpen L 2).divergence (fun e ↦ val (l e)) v = s v) ∧
        IsLinkPEPS b₀ (C * (L : ℝ) ^ c * Fintype.card B) Ψ := by
  classical
  obtain ⟨A, hA0, hA, hne, θ, hθ⟩ := h
  -- the configurations of the grid that obey Gauss' law
  let Q : Config (Qudits (SquareLatticeVertex L L) q) → Prop := fun c ↦
    ∀ v, IsLocalGauss σ b₀ val s v (fun ie ↦ edgeLabel (fluxLabel σ) c ie.1) (c v)
  have hQ (c) (hc : gridState (linkPos L) σ b₀ Ω c ≠ 0) : Q c := by
    obtain ⟨h1, h2⟩ := (gridState_ne_zero_iff _ _ _ _ _).1 hc
    exact (forall_isLocalGauss_iff σ s hb c).2 ⟨h2, hs _ h1⟩
  have hL2 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hL)
  obtain ⟨r, ψ, h8, h9, h10, h10'⟩ := exists_restrict_norm_sub_le Q
    ((norm_gridState _ _ _ _).trans hΩ) hQ hne hL2 hθ
  have h11 (c) (hc : ψ c ≠ 0) : Q c := by
    by_contra h12
    exact hc (h10' c h12)
  -- the state of the links
  obtain ⟨Ψ, hΨ, h12⟩ := exists_gridState_eq (linkPos L) σ b₀ (ψ := ψ) fun c hc ↦
    ((forall_isLocalGauss_iff σ s hb c).1 (h11 c hc)).1
  refine ⟨Ψ, ?_, ?_, fun l hl ↦ ?_, ?_⟩
  · exact (norm_gridState (linkPos L) σ b₀ Ψ).symm.trans ((congrArg _ h12).trans h8)
  · rw [← norm_gridState (linkPos L) σ b₀, gridState_sub, h12, div_eq_mul_inv]
    exact h9
  · rw [hΨ] at hl
    have := ((forall_isLocalGauss_iff σ s hb _).1 (h11 _ hl)).2
    rwa [Equiv.apply_symm_apply] at this
  · have hL1 : 0 < L := by omega
    let v₀ : SquareLatticeVertex L L := (⟨0, hL1⟩, ⟨0, hL1⟩)
    have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨b₀⟩
    refine ⟨q, σ, A.constrain (fluxLabel σ) fun v μ p ↦ (if v = v₀ then r else 1) *
      if IsLocalGauss σ b₀ val s v μ p then 1 else 0, fun e ↦ ⟨Nat.mul_pos (hA0 e) hB, ?_⟩,
        fun c ↦ ?_⟩
    · change ((A.bondDim e * Fintype.card B : ℕ) : ℝ) ≤ _
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (hA e) (Nat.cast_nonneg _)
    · rw [stateCoeff_constrain, h12, prod_mul_distrib, prod_ite_eq' univ v₀, prod_ite_zero]
      simp only [mem_univ, ite_true, prod_const_one, forall_true_left]
      by_cases hc : Q c
      · rw [h10 c hc, ite_eq_left hc, mul_one, mul_comm]
        rfl
      · rw [h10' c hc, ite_eq_right hc, mul_zero, mul_zero]

end Gauss

end GroundStatePEPS

end LGT
