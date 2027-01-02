/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathNodup
import LGTLean.Models.PureGauge.TwoFieldHamiltonian
import LGTLean.Net.CoverPotential
import LGTLean.Net.PlacedStates
import LGTLean.Net.TermPotential
import LGTLean.Realization.HaarHolonomy

/-!
# The gauge theory of a finite group in two fields on an infinite lattice

For a finite group `G`, abelian or not, the Hamiltonian

  `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

on the links of an infinite lattice with finitely many links at every vertex and finitely many
plaquettes at every link (`LGT.CellSystem`) is a potential (`LGT.CellSystem.potential`). `P_e` is
the mean over the values of a link, `Q_p` the projection on trivial holonomy, `R_v` the mean over
the gauge transformations at a vertex, and `P'_e` the projection on `g_e = 1`.

* `LGT.CellSystem.isFiniteRange_potential`: the potential has a finite range if the numbers of links
  at a vertex and of plaquettes at a link are bounded.
* `LGT.Placement`: a finite lattice placed in the infinite one, such that the finite lattice has all
  the links at its vertices.
* `LGT.Placement.totalOn_potential`: on the states of the finite lattice the operator of the
  potential is the Hamiltonian of the finite lattice.
-/

open Finset Function ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

open GroupElement

/-- **A lattice with finitely many cells at every cell**, possibly infinite. -/
structure CellSystem (𝕍 𝔼 ℙ : Type*) [DecidableEq 𝔼] where
  /-- The vertices and the links. -/
  graph : Lattice 𝕍 𝔼
  /-- The plaquettes. -/
  plaq : ℙ → Σ x, graph.Path x x
  /-- The links at a vertex. -/
  linksAt : 𝕍 → Finset 𝔼
  /-- The plaquettes at a link. -/
  faces : 𝔼 → Finset ℙ
  mem_linksAt : ∀ v e, e ∈ linksAt v ↔ graph.src e = v ∨ graph.dst e = v
  mem_faces : ∀ e p, p ∈ faces e ↔ e ∈ (plaq p).2.links

namespace CellSystem

variable {𝕍 𝔼 ℙ : Type*} [DecidableEq 𝕍] [DecidableEq 𝔼] (𝒮 : CellSystem 𝕍 𝔼 ℙ)
  {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-! ### Potentials of four families of operators -/

section Family

variable [DecidableEq ℙ] {κ : Type*}

/-- **The potential `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`** of
four families of operators on the links, the plaquettes and the stars of the vertices. -/
def familyPotential (P : 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (Q : ℙ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (R : 𝕍 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (P' : 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (a b J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  Potential.ofCover (fun e ↦ {e}) (fun e ↦ {e}) (fun e ↦ (a : ℂ) • (1 - P e)) +
    Potential.ofCover 𝒮.faces (fun p ↦ (𝒮.plaq p).2.links) (fun p ↦ (b : ℂ) • (1 - Q p)) +
    (Potential.ofCover (fun e ↦ {𝒮.graph.src e, 𝒮.graph.dst e}) 𝒮.linksAt
      (fun v ↦ (J : ℂ) • (1 - R v)) +
    Potential.ofCover (fun e ↦ {e}) (fun e ↦ {e}) (fun e ↦ (h : ℂ) • (1 - P' e)))

/-- **Self-adjoint local operators** on the sites `T i`, of norm at most one. -/
structure IsLocalFamily {ι : Type*} (T : ι → Finset 𝔼)
    (P : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop where
  star_eq : ∀ i, star (P i) = P i
  mem_region : ∀ i, P i ∈ (configNet 𝔼 κ).region (T i)
  norm_le : ∀ i, ‖P i‖ ≤ 1

variable {P P' : 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Q : ℙ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  {R : 𝕍 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

/-- **The potential has a finite range**, with constants that depend on bounds for the couplings
only. -/
theorem isFiniteRange_familyPotential (hP : IsLocalFamily (fun e ↦ {e}) P)
    (hQ : IsLocalFamily (fun p ↦ (𝒮.plaq p).2.links) Q) (hR : IsLocalFamily 𝒮.linksAt R)
    (hP' : IsLocalFamily (fun e ↦ {e}) P') {ρ : 𝔼 → ℕ} {r q m : ℕ} {K a b J h A B C D : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : |J| ≤ C) (hD : |h| ≤ D) (hm : ∀ e, #(𝒮.faces e) ≤ m)
    (hq : 1 ≤ q) (hp : ∀ p, #(𝒮.plaq p).2.links ≤ q) (hv : ∀ v, #(𝒮.linksAt v) ≤ q)
    (hpr : ∀ p, ∀ e ∈ (𝒮.plaq p).2.links, ∀ e' ∈ (𝒮.plaq p).2.links, ρ e ≤ ρ e' + r)
    (hvr : ∀ v, ∀ e ∈ 𝒮.linksAt v, ∀ e' ∈ 𝒮.linksAt v, ρ e ≤ ρ e' + r)
    (hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K) :
    IsFiniteRange (𝒮.familyPotential P Q R P' a b J h) ρ r q
      ((1 : ℕ) * (A * 2) + m * (B * 2) + ((2 : ℕ) * (C * 2) + (1 : ℕ) * (D * 2))) K := by
  have hA0 := (abs_nonneg a).trans hA
  have hB0 := (abs_nonneg b).trans hB
  have hC0 := (abs_nonneg J).trans hC
  have hD0 := (abs_nonneg h).trans hD
  have t1 := fun e ↦ term_properties (hP.star_eq e) (hP.mem_region e) (hP.norm_le e) a
  have t2 := fun p ↦ term_properties (hQ.star_eq p) (hQ.mem_region p) (hQ.norm_le p) b
  have t3 := fun v ↦ term_properties (hR.star_eq v) (hR.mem_region v) (hR.norm_le v) J
  have t4 := fun e ↦ term_properties (hP'.star_eq e) (hP'.mem_region e) (hP'.norm_le e) h
  have hs1 : ∀ v : 𝔼, ∀ x ∈ ({v} : Finset 𝔼), v ∈ ({x} : Finset 𝔼) := fun v x hx ↦
    mem_singleton.2 (mem_singleton.1 hx).symm
  have hs2 : ∀ v : 𝔼, ∀ x ∈ ({v} : Finset 𝔼), ∀ y ∈ ({v} : Finset 𝔼), ρ x ≤ ρ y + r :=
    fun v x hx y hy ↦ by
      rw [mem_singleton.1 hx, mem_singleton.1 hy]
      exact Nat.le_add_right _ _
  refine ((IsFiniteRange.ofCover (fun e ↦ (t1 e).1) (fun e ↦ (t1 e).2.1) (by positivity)
    (fun e ↦ (t1 e).2.2.trans (by linarith)) (fun e ↦ (card_singleton e).le) hs1
    (fun e ↦ (card_singleton e).le.trans hq) hs2 hK).add
    (IsFiniteRange.ofCover (fun p ↦ (t2 p).1) (fun p ↦ (t2 p).2.1) (by positivity)
      (fun p ↦ (t2 p).2.2.trans (by linarith)) hm (fun p e he ↦ (𝒮.mem_faces e p).2 he) hp hpr
      hK)).add
    ((IsFiniteRange.ofCover (fun v ↦ (t3 v).1) (fun v ↦ (t3 v).2.1) (by positivity)
      (fun v ↦ (t3 v).2.2.trans (by linarith)) (fun e ↦ card_le_two) (fun v e he ↦ ?_) hv hvr
      hK).add
    (IsFiniteRange.ofCover (fun e ↦ (t4 e).1) (fun e ↦ (t4 e).2.1) (by positivity)
      (fun e ↦ (t4 e).2.2.trans (by linarith)) (fun e ↦ (card_singleton e).le) hs1
      (fun e ↦ (card_singleton e).le.trans hq) hs2 hK))
  rcases (𝒮.mem_linksAt v e).1 he with h1 | h1 <;> simp [h1]

end Family

/-! ### The operators -/

omit [Fintype G] [DecidableEq G] in
theorem isActionOn_link (e : 𝔼) :
    IsActionOn {e} fun (k : G) (x : 𝔼 → G) ↦ x * Pi.mulSingle e k where
  acts k := ⟨fun x e' he' ↦ by simp [Pi.mulSingle_eq_of_ne (show e' ≠ e by simpa using he')],
    fun x y h e' he' ↦ by simp [h e' he']⟩
  inv_left k x := by rw [mul_assoc, Pi.mulSingle_inv, mul_inv_cancel, mul_one]

omit [Fintype G] [DecidableEq G] in
theorem isActionOn_vertex (v : 𝕍) : IsActionOn (𝒮.linksAt v) fun (k : G) (x : 𝔼 → G) ↦
    gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x where
  acts k := ⟨fun x e he ↦ by
    rw [𝒮.mem_linksAt, not_or] at he
    simp [gaugeAct, Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2],
    fun x y h e he ↦ by simp only [gaugeAct, h e he]⟩
  inv_left k x := by
    rw [gaugeAct_gaugeAct, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, gaugeAct_one]

variable (G) in
/-- The mean over the values of a link: the projection on zero flux. -/
def linkMean (e : 𝔼) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  meanOp {e} fun k x ↦ x * Pi.mulSingle e k

variable (G) in
/-- The mean over the gauge transformations at a vertex: the projection on no charge. -/
def vertexMean (v : 𝕍) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  meanOp (𝒮.linksAt v) fun k x ↦ gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x

variable (G) in
/-- The projection on trivial holonomy of a plaquette. -/
def flatOp (p : ℙ) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if (𝒮.plaq p).2.holonomy x = 1 then 1 else 0) 1

variable (G) in
/-- The projection on the value one of a link. -/
def unitOp (e : 𝔼) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if x e = 1 then 1 else 0) 1

omit [DecidableEq 𝔼] [Group G] [Fintype G] [DecidableEq G] in
theorem norm_indicator_le (Q : (𝔼 → G) → Prop) [DecidablePred Q] (x : 𝔼 → G) :
    ‖(if Q x then 1 else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> simp

omit [DecidableEq 𝕍] in
theorem flatOp_mem_region (p : ℙ) :
    𝒮.flatOp G p ∈ (configNet 𝔼 G).region (𝒮.plaq p).2.links := by
  refine diagShift_mem_region (norm_indicator_le _) 1 (fun x y h ↦ ?_) fun _ _ ↦ rfl
  have h1 : (𝒮.plaq p).2.holonomy x = (𝒮.plaq p).2.holonomy y :=
    (𝒮.plaq p).2.holonomy_congr fun e he ↦ h e (by
      rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
      exact he)
  simp only [h1]

theorem unitOp_mem_region (e : 𝔼) : unitOp G e ∈ (configNet 𝔼 G).region {e} := by
  refine diagShift_mem_region (norm_indicator_le _) 1 (fun x y h ↦ ?_) fun _ _ ↦ rfl
  simp only [h e (mem_singleton_self e)]

omit [DecidableEq 𝕍] in
theorem star_flatOp (p : ℙ) : star (𝒮.flatOp G p) = 𝒮.flatOp G p :=
  star_diagShift_one_right (norm_indicator_le _) fun x ↦ by split_ifs <;> simp

theorem star_unitOp (e : 𝔼) : star (unitOp G e) = unitOp G e :=
  star_diagShift_one_right (norm_indicator_le _) fun x ↦ by split_ifs <;> simp

/-! ### The potential -/

variable [DecidableEq ℙ]

variable (G) in
/-- **The potential of the gauge theory in two fields.** -/
def potential (a b J h : ℝ) : Finset 𝔼 → ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  𝒮.familyPotential (linkMean G) (𝒮.flatOp G) (𝒮.vertexMean G) (unitOp G) a b J h

/-- **The potential has a finite range**, with constants that depend on bounds for the couplings
only. -/
theorem isFiniteRange_potential {ρ : 𝔼 → ℕ} {r q m : ℕ} {K a b J h A B C D : ℝ}
    (hA : |a| ≤ A) (hB : |b| ≤ B) (hC : |J| ≤ C) (hD : |h| ≤ D) (hm : ∀ e, #(𝒮.faces e) ≤ m)
    (hq : 1 ≤ q) (hp : ∀ p, #(𝒮.plaq p).2.links ≤ q) (hv : ∀ v, #(𝒮.linksAt v) ≤ q)
    (hpr : ∀ p, ∀ e ∈ (𝒮.plaq p).2.links, ∀ e' ∈ (𝒮.plaq p).2.links, ρ e ≤ ρ e' + r)
    (hvr : ∀ v, ∀ e ∈ 𝒮.linksAt v, ∀ e' ∈ 𝒮.linksAt v, ρ e ≤ ρ e' + r)
    (hK : ∀ Λ : Finset 𝔼, ∑ x ∈ Λ, (1 / 2 : ℝ) ^ ρ x ≤ K) :
    IsFiniteRange (𝒮.potential G a b J h) ρ r q
      ((1 : ℕ) * (A * 2) + m * (B * 2) + ((2 : ℕ) * (C * 2) + (1 : ℕ) * (D * 2))) K :=
  𝒮.isFiniteRange_familyPotential
    { star_eq := fun e ↦ star_meanOp (isActionOn_link (G := G) e)
      mem_region := fun _ ↦ meanOp_mem_region
      norm_le := fun e ↦ norm_meanOp_le (isActionOn_link e) }
    { star_eq := 𝒮.star_flatOp
      mem_region := 𝒮.flatOp_mem_region
      norm_le := fun _ ↦ norm_diagShift_le (norm_indicator_le _) 1 }
    { star_eq := fun v ↦ star_meanOp (𝒮.isActionOn_vertex (G := G) v)
      mem_region := fun _ ↦ meanOp_mem_region
      norm_le := fun v ↦ norm_meanOp_le (𝒮.isActionOn_vertex v) }
    { star_eq := star_unitOp
      mem_region := unitOp_mem_region
      norm_le := fun _ ↦ norm_diagShift_le (norm_indicator_le _) 1 } hA hB hC hD hm hq hp hv hpr
    hvr hK

end CellSystem

/-! ### Finite lattices in the infinite one -/

variable {𝕍 𝔼 ℙ : Type*} [DecidableEq 𝔼] {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
  [DecidableEq E]

/-- **A finite lattice placed in an infinite one**, with all links at its vertices. -/
structure Placement (G : Type*) [Group G] (Λ : Lattice V E) (plaq : P → Σ x, Λ.Path x x)
    (𝒮 : CellSystem 𝕍 𝔼 ℙ) where
  /-- The links. -/
  link : E ↪ 𝔼
  /-- The vertices. -/
  vertex : V ↪ 𝕍
  /-- The plaquettes. -/
  square : P ↪ ℙ
  src_link : ∀ e, 𝒮.graph.src (link e) = vertex (Λ.src e)
  dst_link : ∀ e, 𝒮.graph.dst (link e) = vertex (Λ.dst e)
  mem_vertex : ∀ v, v ∈ univ.map vertex ↔ 𝒮.linksAt v ⊆ univ.map link
  mem_square : ∀ p, p ∈ univ.map square ↔ (𝒮.plaq p).2.links ⊆ univ.map link
  holonomy_eq : ∀ p (x : 𝔼 → G), (𝒮.plaq (square p)).2.holonomy x =
    (plaq p).2.holonomy fun e ↦ x (link e)

namespace Placement

variable {𝒮 : CellSystem 𝕍 𝔼 ℙ} {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {Λ : Lattice V E} {plaq : P → Σ x, Λ.Path x x} (w : Placement G Λ plaq 𝒮)

theorem linkMean_placed (e : E) (f : (E → G) → ℂ) :
    CellSystem.linkMean G (w.link e) (placed w.link f) =
      placed w.link fun g ↦ (Fintype.card G : ℂ)⁻¹ * ∑ k, f (update g e k) := by
  have h1 := meanOp_placed (w := w.link) (CellSystem.isActionOn_link (G := G) (w.link e))
    (singleton_subset_iff.2 (mem_map_of_mem _ (mem_univ e)))
    (ψ := fun k g ↦ g * Pi.mulSingle e k) (fun k g e' ↦ by
      simp only [Pi.mul_apply, placeValues_apply, Pi.mulSingle_apply, w.link.injective.eq_iff]) f
  refine h1.trans (congrArg _ (funext fun g ↦ congrArg _ ?_))
  refine Fintype.sum_equiv (Equiv.mulLeft (g e)) _ _ fun k ↦ congrArg f (funext fun e' ↦ ?_)
  by_cases he : e' = e
  · subst he
    simp
  · simp [he]

theorem flatOp_placed (p : P) (f : (E → G) → ℂ) :
    𝒮.flatOp G (w.square p) (placed w.link f) =
      placed w.link fun g ↦ if (plaq p).2.holonomy g = 1 then f g else 0 := by
  rw [CellSystem.flatOp, diagShift_placed (CellSystem.norm_indicator_le _)]
  simp only [w.holonomy_eq, placeValues_apply, ite_mul, one_mul, zero_mul]

theorem unitOp_placed (e : E) (f : (E → G) → ℂ) :
    CellSystem.unitOp G (w.link e) (placed w.link f) =
      placed w.link fun g ↦ if g e = 1 then f g else 0 := by
  rw [CellSystem.unitOp, diagShift_placed (CellSystem.norm_indicator_le _)]
  simp only [placeValues_apply, ite_mul, one_mul, zero_mul]

variable [DecidableEq 𝕍] [DecidableEq V]

theorem vertexMean_placed (v : V) (f : (E → G) → ℂ) :
    𝒮.vertexMean G (w.vertex v) (placed w.link f) = placed w.link fun g ↦
      (Fintype.card G : ℂ)⁻¹ * ∑ k, f (gaugeAct (Λ := Λ) (Pi.mulSingle v k) g) :=
  meanOp_placed (𝒮.isActionOn_vertex (w.vertex v))
    ((w.mem_vertex _).1 (mem_map_of_mem _ (mem_univ v))) (fun k g e ↦ by
      simp only [gaugeAct, placeValues_apply, w.src_link, w.dst_link, Pi.mulSingle_apply,
        w.vertex.injective.eq_iff]) f

omit [Fintype G] [DecidableEq G] [DecidableEq V] in
/-- **The operator of a potential of four families** in the region of the finite lattice. -/
theorem totalOn_familyPotential [DecidableEq ℙ] {κ : Type*}
    (hv : ∀ v, (𝒮.linksAt v).Nonempty) (hp : ∀ p, (𝒮.plaq p).2.links.Nonempty)
    (A D : 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (B : ℙ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (C : 𝕍 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (a b J h : ℝ) :
    Potential.totalOn (univ.map w.link) (𝒮.familyPotential A B C D a b J h) =
      ∑ e, (a : ℂ) • (1 - A (w.link e)) + ∑ p, (b : ℂ) • (1 - B (w.square p)) +
        (∑ v, (J : ℂ) • (1 - C (w.vertex v)) + ∑ e, (h : ℂ) • (1 - D (w.link e))) := by
  have hs1 : ∀ v : 𝔼, ∀ x ∈ ({v} : Finset 𝔼), v ∈ ({x} : Finset 𝔼) := fun v x hx ↦
    mem_singleton.2 (mem_singleton.1 hx).symm
  have hs2 : ∀ e : 𝔼, e ∈ univ.map w.link ↔ ({e} : Finset 𝔼) ⊆ univ.map w.link := fun e ↦
    singleton_subset_iff.symm
  rw [CellSystem.familyPotential, Potential.totalOn_add, Potential.totalOn_add,
    Potential.totalOn_add, Potential.totalOn_ofCover _ hs1 (fun e ↦ singleton_nonempty e) hs2,
    Potential.totalOn_ofCover _ (fun p e he ↦ (𝒮.mem_faces e p).2 he) hp w.mem_square,
    Potential.totalOn_ofCover _ (fun v e he ↦ by
      rcases (𝒮.mem_linksAt v e).1 he with h1 | h1 <;> simp [h1]) hv w.mem_vertex,
    Potential.totalOn_ofCover _ hs1 (fun e ↦ singleton_nonempty e) hs2]
  simp only [sum_map]

/-- **The operator of the potential on the states of the finite lattice** is its Hamiltonian. -/
theorem totalOn_potential [DecidableEq ℙ] (hv : ∀ v, (𝒮.linksAt v).Nonempty)
    (hp : ∀ p, (𝒮.plaq p).2.links.Nonempty) (a b J h : ℝ) (f : EuclideanSpace ℂ (E → G)) :
    Potential.totalOn (univ.map w.link) (𝒮.potential G a b J h) (placed w.link fun g ↦ f g) =
      placed w.link fun g ↦ twoFieldHamiltonian Λ plaq a b J h f g := by
  rw [CellSystem.potential, w.totalOn_familyPotential hv hp]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, linkMean_placed, flatOp_placed, vertexMean_placed, unitOp_placed]
  refine placed_ext (fun g ↦ ?_) fun x y hy hxy ↦ ?_
  · simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, placed_apply]
    simp only [twoFieldHamiltonian, waveHamiltonian, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, linkAverage_apply,
      flatPart_apply, vertexAverage_apply, unitPart_apply, smul_eq_mul, mul_sum]
  · simp only [lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, placed_apply_of_notMem _ hy hxy, sub_zero,
      smul_zero, sum_const_zero, add_zero]

end Placement

end LGT

end
