/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LatticeSymmetry
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.PlaquettePairsSU2
import LGTLean.Realization.SU2Characters
import LGTLean.Reduction.BandCovariance

/-!
# The reflections of the axes of the torus

The reflection of the axis `i` maps the point `x` of the hypercubic torus to the point with the
coordinate `- x_i` in the place of `x_i`. It reverses the links of the direction `i`
(`LGT.YangMills.axisReflection`). A plaquette with the directions `{μ, ν}` goes to one with the same
directions, up to the orientation and the point where the path begins
(`LGT.YangMills.reflectPlaquettes`).

For `SU(2)` there are unitary operators `S_i` with `S_i² = 1` on the states of the torus that
preserve the gauge-invariant states, commute with the Hamiltonian, if all plaquettes have the same
coupling, and map `tr U_p` to `tr U_{r_i p}`
(`LGT.YangMills.IsLinkBasis.IsAxisReflection`, `LGT.YangMills.IsLinkBasis.exists_axisReflection`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

variable {L D : ℕ}

/-- The reflection of the axis `i` on the points of the torus. -/
def reflectSites (L : ℕ) (i : Fin D) (x : Fin D → ZMod L) : Fin D → ZMod L :=
  Function.update x i (-x i)

theorem reflectSites_reflectSites (i : Fin D) (x : Fin D → ZMod L) :
    reflectSites L i (reflectSites L i x) = x := by
  funext κ
  by_cases h : κ = i
  · subst h
    simp [reflectSites]
  · simp [reflectSites, h]

theorem reflectSites_add_single_same (i : Fin D) (x : Fin D → ZMod L) :
    reflectSites L i (x + Pi.single i 1) = reflectSites L i x - Pi.single i 1 := by
  funext κ
  by_cases h : κ = i
  · subst h
    simp [reflectSites]
    ring
  · simp [reflectSites, h]

theorem reflectSites_sub_single_same (i : Fin D) (x : Fin D → ZMod L) :
    reflectSites L i (x - Pi.single i 1) = reflectSites L i x + Pi.single i 1 := by
  funext κ
  by_cases h : κ = i
  · subst h
    simp [reflectSites]
    ring
  · simp [reflectSites, h]

theorem reflectSites_add_single_ne {i κ : Fin D} (h : κ ≠ i) (x : Fin D → ZMod L) :
    reflectSites L i (x + Pi.single κ 1) = reflectSites L i x + Pi.single κ 1 := by
  funext ρ
  by_cases hρ : ρ = i
  · subst hρ
    simp [reflectSites, h.symm]
  · simp [reflectSites, hρ]

/-- The reflection of the axis `i` on the links. -/
def reflectLinks (L : ℕ) (i : Fin D) (e : (Fin D → ZMod L) × Fin D) : (Fin D → ZMod L) × Fin D :=
  if e.2 = i then (reflectSites L i e.1 - Pi.single i 1, i) else (reflectSites L i e.1, e.2)

theorem reflectLinks_reflectLinks (i : Fin D) (e : (Fin D → ZMod L) × Fin D) :
    reflectLinks L i (reflectLinks L i e) = e := by
  obtain ⟨x, κ⟩ := e
  by_cases h : κ = i
  · subst h
    simp [reflectLinks, reflectSites_sub_single_same, reflectSites_reflectSites]
  · simp [reflectLinks, h, reflectSites_reflectSites]

variable (L) in
/-- **The reflection of the axis `i`**, a symmetry of the torus that reverses the links of the
direction `i`. -/
def axisReflection (i : Fin D) : (hypercubicTorus L D).Iso (hypercubicTorus L D) where
  vertex := ⟨reflectSites L i, reflectSites L i, reflectSites_reflectSites i,
    reflectSites_reflectSites i⟩
  link := ⟨reflectLinks L i, reflectLinks L i, reflectLinks_reflectLinks i,
    reflectLinks_reflectLinks i⟩
  rev e := decide (e.2 = i)
  src_link e := by
    obtain ⟨x, κ⟩ := e
    by_cases h : κ = i
    · subst h
      simp [reflectLinks, reflectSites_add_single_same]
    · simp [reflectLinks, h]
  dst_link e := by
    obtain ⟨x, κ⟩ := e
    by_cases h : κ = i
    · subst h
      simp [reflectLinks]
    · simp [reflectLinks, h, reflectSites_add_single_ne]

variable {G : Type*} [Group G]

theorem pullConfig_axisReflection_same (i : Fin D) (u : (Fin D → ZMod L) × Fin D → G)
    (x : Fin D → ZMod L) : pullConfig (axisReflection L i) u (x, i) =
      (u (reflectSites L i x - Pi.single i 1, i))⁻¹ := by
  simp [pullConfig, axisReflection, reflectLinks]

theorem pullConfig_axisReflection_ne {i κ : Fin D} (h : κ ≠ i)
    (u : (Fin D → ZMod L) × Fin D → G) (x : Fin D → ZMod L) :
    pullConfig (axisReflection L i) u (x, κ) = u (reflectSites L i x, κ) := by
  simp [pullConfig, axisReflection, reflectLinks, h]

theorem pullConfig_axisReflection_twice (i : Fin D) (u : (Fin D → ZMod L) × Fin D → G) :
    pullConfig (axisReflection L i) (pullConfig (axisReflection L i) u) = u := by
  funext ⟨x, κ⟩
  by_cases h : κ = i
  · subst h
    rw [pullConfig_axisReflection_same, pullConfig_axisReflection_same,
      reflectSites_sub_single_same, reflectSites_reflectSites, add_sub_cancel_right, inv_inv]
  · rw [pullConfig_axisReflection_ne h, pullConfig_axisReflection_ne h, reflectSites_reflectSites]

/-- The point where the image of a plaquette begins. -/
def reflectCorner (L : ℕ) (i : Fin D) (q : {μν : Fin D × Fin D // μν.1 < μν.2})
    (x : Fin D → ZMod L) : Fin D → ZMod L :=
  if i = q.val.1 ∨ i = q.val.2 then reflectSites L i x - Pi.single i 1 else reflectSites L i x

theorem reflectCorner_reflectCorner (i : Fin D) (q : {μν : Fin D × Fin D // μν.1 < μν.2})
    (x : Fin D → ZMod L) : reflectCorner L i q (reflectCorner L i q x) = x := by
  by_cases h : i = q.val.1 ∨ i = q.val.2
  · simp only [reflectCorner, h, ite_true]
    rw [reflectSites_sub_single_same, reflectSites_reflectSites, add_sub_cancel_right]
  · simp only [reflectCorner, h, ite_false, reflectSites_reflectSites]

/-- The reflection of the axis `i` on the plaquettes. The directions do not change. -/
def reflectPlaquettes (L : ℕ) (i : Fin D) : Equiv.Perm (PlaquetteIndex L D) where
  toFun p := (reflectCorner L i p.2 p.1, p.2)
  invFun p := (reflectCorner L i p.2 p.1, p.2)
  left_inv p := Prod.ext (reflectCorner_reflectCorner i p.2 p.1) rfl
  right_inv p := Prod.ext (reflectCorner_reflectCorner i p.2 p.1) rfl

/-- A class function on a loop of four links. -/
private theorem class_loop {X : Type*} {f : G → X} (hf : ∀ g h, f (g * h) = f (h * g))
    (a b c d : G) :
    f (a⁻¹ * b * c⁻¹⁻¹ * d⁻¹) = f (a * d * c⁻¹ * b⁻¹)⁻¹ ∧
      f (c * d⁻¹ * a⁻¹⁻¹⁻¹ * b⁻¹⁻¹) = f (a * d * c⁻¹ * b⁻¹)⁻¹ := by
  have h1 : f (a * d * c⁻¹ * b⁻¹)⁻¹ = f (b * c * d⁻¹ * a⁻¹) := by
    congr 1
    group
  rw [h1]
  constructor
  · rw [hf (b * c * d⁻¹) a⁻¹]
    congr 1
    group
  · rw [show b * c * d⁻¹ * a⁻¹ = b * (c * d⁻¹ * a⁻¹) by group, hf b]
    congr 1
    group

/-- **The orientation of a reflected plaquette**. A reflection in a
direction of the plaquette takes the inverse holonomy, up to conjugacy. -/
theorem holonomy_reflect_oriented {X : Type*} {f : G → X} (hf : ∀ g h, f (g * h) = f (h * g))
    (i : Fin D) (u : (Fin D → ZMod L) × Fin D → G) (p : PlaquetteIndex L D) :
    f ((hypercubicSquares L D p).2.holonomy (pullConfig (axisReflection L i) u)) =
      if i = p.2.val.1 ∨ i = p.2.val.2 then
        f ((hypercubicSquares L D (reflectPlaquettes L i p)).2.holonomy u)⁻¹ else
        f ((hypercubicSquares L D (reflectPlaquettes L i p)).2.holonomy u) := by
  obtain ⟨x, ⟨μ, ν⟩, h⟩ := p
  dsimp only at h
  change f ((hypercubicPlaquette x μ ν).holonomy _) =
    if i = μ ∨ i = ν then
      f ((hypercubicPlaquette (reflectCorner L i ⟨(μ, ν), h⟩ x) μ ν).holonomy u)⁻¹ else
      f ((hypercubicPlaquette (reflectCorner L i ⟨(μ, ν), h⟩ x) μ ν).holonomy u)
  simp only [holonomy_hypercubicPlaquette]
  set y := reflectSites L i x with hy
  by_cases h1 : μ = i
  · subst h1
    have h2 : ν ≠ μ := h.ne'
    rw [pullConfig_axisReflection_same, pullConfig_axisReflection_same,
      pullConfig_axisReflection_ne h2, pullConfig_axisReflection_ne h2,
      reflectSites_add_single_same, reflectSites_add_single_ne h2, ← hy]
    have h3 : reflectCorner L μ ⟨(μ, ν), h⟩ x = y - Pi.single μ 1 := by simp [reflectCorner, hy]
    rw [ite_eq_left (.inl rfl), h3, sub_add_cancel, sub_add_eq_add_sub]
    exact (class_loop hf _ _ _ _).1
  · by_cases h2 : ν = i
    · subst h2
      rw [pullConfig_axisReflection_same, pullConfig_axisReflection_same,
        pullConfig_axisReflection_ne h1, pullConfig_axisReflection_ne h1,
        reflectSites_add_single_same, reflectSites_add_single_ne h1, ← hy]
      have h3 : reflectCorner L ν ⟨(μ, ν), h⟩ x = y - Pi.single ν 1 := by simp [reflectCorner, hy]
      rw [ite_eq_left (.inr rfl), h3, sub_add_cancel, sub_add_eq_add_sub]
      simpa using (class_loop hf (u (y - Pi.single ν 1, μ)) (u (y - Pi.single ν 1, ν))
        (u (y, μ)) (u (y + Pi.single μ 1 - Pi.single ν 1, ν))).2
    · have h3 : reflectCorner L i ⟨(μ, ν), h⟩ x = y := by
        simp [reflectCorner, hy, Ne.symm h1, Ne.symm h2]
      rw [pullConfig_axisReflection_ne h1, pullConfig_axisReflection_ne h1,
        pullConfig_axisReflection_ne h2, pullConfig_axisReflection_ne h2,
        reflectSites_add_single_ne h1, reflectSites_add_single_ne h2, h3, ite_eq_right
          (not_or.mpr ⟨Ne.symm h1, Ne.symm h2⟩)]

/-- **The holonomy of a plaquette under a reflection.** A function on the group that is constant on
conjugacy classes and takes the same value at `g` and `g⁻¹` has at the holonomy of `p` in the
reflected configuration the value at the holonomy of the image of `p`. -/
theorem holonomy_reflectPlaquettes {X : Type*} {f : G → X} (hf : ∀ g h, f (g * h) = f (h * g))
    (hf' : ∀ g, f g⁻¹ = f g) (i : Fin D) (u : (Fin D → ZMod L) × Fin D → G)
    (p : PlaquetteIndex L D) :
    f ((hypercubicSquares L D p).2.holonomy (pullConfig (axisReflection L i) u)) =
      f ((hypercubicSquares L D (reflectPlaquettes L i p)).2.holonomy u) := by
  rw [holonomy_reflect_oriented hf, hf', ite_self]

section Operators

variable [NeZero L] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c)

/-- **The reflections of the axes on the states of the torus for `SU(2)`**: operators `S_i` with
`S_i² = 1` that preserve scalar products and the gauge-invariant states, fix the state without flux,
map `tr U_p` to `tr U_{r_i p}`, and commute with the electric energy and with the magnetic energy,
if all links and all plaquettes have the same couplings. -/
structure IsLinkBasis.IsAxisReflection (S : Fin D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ) : Prop where
  inner : ∀ i ψ ψ', ⟪S i ψ, S i ψ'⟫_ℂ = ⟪ψ, ψ'⟫_ℂ
  involutive : ∀ i ψ, S i (S i ψ) = ψ
  vacuum : ∀ i, S i (ketL2 fun _ ↦ o) = ketL2 fun _ ↦ o
  mem_invariantLinks : ∀ i, ∀ ψ ∈ invariantLinks b (hypercubicTorus L D),
    S i ψ ∈ invariantLinks b (hypercubicTorus L D)
  loopOperator : ∀ i (p : PlaquetteIndex L D) ψ,
    S i (hb.loopOperator (hypercubicSquares L D p).2.steps ψ) =
      hb.loopOperator (hypercubicSquares L D (reflectPlaquettes L i p)).2.steps (S i ψ)
  electric : ∀ i (a : ℝ) (ψ w : ConfigL2 ((Fin D → ZMod L) × Fin D) κ),
    (∀ x, w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * ψ x) →
      ∀ x, S i w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * S i ψ x
  magnetic : ∀ i (β : ℂ) ψ, S i ((∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps) ψ) =
    (∑ p : PlaquetteIndex L D, hb.magneticOperator β (hypercubicSquares L D p).2.steps) (S i ψ)

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] in
/-- The reflections of the axes are symmetries of the Hamiltonian. -/
theorem IsLinkBasis.IsAxisReflection.isEnergySymmetry {hb : IsLinkBasis μ
      continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c}
    {S : Fin D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ} (hS : hb.IsAxisReflection S) (β : ℂ) (a : ℝ)
    (i : Fin D) : IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator β (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) (S i) := by
  refine ⟨hS.inner i, hS.mem_invariantLinks i, fun ψ z hz x ↦ ?_⟩
  have h2 := hS.electric i a ψ (z - (∑ p : PlaquetteIndex L D,
    hb.magneticOperator β (hypercubicSquares L D p).2.steps) ψ) (fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
  rw [map_sub, hS.magnetic, lp.coeFn_sub, Pi.sub_apply] at h2
  exact sub_eq_iff_eq_add.1 h2

/-- **The reflections of the axes for `SU(2)`** exist. -/
theorem IsLinkBasis.exists_axisReflection (hT : IsColourBasis T) (L D : ℕ) [NeZero L] :
    ∃ S : Fin D → ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
      ConfigL2 ((Fin D → ZMod L) × Fin D) κ, hb.IsAxisReflection S := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := Fin D → ZMod L) (E := (Fin D → ZMod L) × Fin D)
    specialUnitaryHom_injective (hypercubicTorus L D)
  -- the trace of a plaquette
  have htr : ∀ (i : Fin D) (u : (Fin D → ZMod L) × Fin D → specialUnitaryGroup (Fin 2) ℂ)
      (p : PlaquetteIndex L D) (β : ℂ),
      β * (specialUnitaryHom (Fin 2) ((hypercubicSquares L D p).2.holonomy
          (pullConfig (axisReflection L i) u))).trace +
        star β * (specialUnitaryHom (Fin 2) ((hypercubicSquares L D p).2.reverse.holonomy
          (pullConfig (axisReflection L i) u))).trace =
      β * (specialUnitaryHom (Fin 2) ((hypercubicSquares L D
          (reflectPlaquettes L i p)).2.holonomy u)).trace +
        star β * (specialUnitaryHom (Fin 2) ((hypercubicSquares L D
          (reflectPlaquettes L i p)).2.reverse.holonomy u)).trace := fun i u p β ↦ by
    have h1 := holonomy_reflectPlaquettes
      (f := fun g ↦ (specialUnitaryHom (Fin 2) g).trace)
      (fun g h ↦ by rw [map_mul, map_mul, Matrix.trace_mul_comm]) trace_specialUnitaryHom_inv i u p
    rw [Lattice.Path.holonomy_reverse, Lattice.Path.holonomy_reverse,
      trace_specialUnitaryHom_inv, trace_specialUnitaryHom_inv, h1]
  refine ⟨fun i ↦ latticeSymmetry J (axisReflection L i), fun i ↦ inner_latticeSymmetry _,
    fun i ↦ latticeSymmetry_latticeSymmetry _ (pullConfig_axisReflection_twice i),
    fun i ↦ hb.latticeSymmetry_vacuum hJ _,
    fun i ψ hψ ↦ hb.latticeSymmetry_mem_invariantLinks hJ _ hψ, fun i p ψ ↦ ?_,
    fun i a ψ w hw ↦ hb.latticeSymmetry_electric hJ hT _ a hw, fun i β ψ ↦ ?_⟩
  · have h1 := hb.latticeSymmetry_magnetic hJ (axisReflection L i) (P := Unit) (P' := Unit)
      (β := fun _ ↦ 1) (β' := fun _ ↦ 1) (plaq := fun _ ↦ hypercubicSquares L D p)
      (plaq' := fun _ ↦ hypercubicSquares L D (reflectPlaquettes L i p))
      (fun u ↦ Finset.sum_congr rfl fun _ _ ↦ htr i u p 1) ψ
    simp only [Finset.univ_unique, Finset.sum_singleton, hb.magneticOperator_two,
      _root_.smul_apply, map_smul, orientedSteps, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := smul_right_injective (ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (by norm_num) h1
    rw [h2]
  · exact hb.latticeSymmetry_magnetic hJ (axisReflection L i) (P := PlaquetteIndex L D)
      (P' := PlaquetteIndex L D) (β := fun _ ↦ β) (β' := fun _ ↦ β)
      (plaq := hypercubicSquares L D) (plaq' := hypercubicSquares L D) (fun u ↦ by
        rw [magneticValue, magneticValue, ← Equiv.sum_comp (reflectPlaquettes L i) fun p ↦
          β * (specialUnitaryHom (Fin 2) ((hypercubicSquares L D p).2.holonomy u)).trace +
            star β * (specialUnitaryHom (Fin 2)
              ((hypercubicSquares L D p).2.reverse.holonomy u)).trace]
        exact Finset.sum_congr rfl fun p _ ↦ htr i u p β) ψ

end Operators

end YangMills

end LGT

end
