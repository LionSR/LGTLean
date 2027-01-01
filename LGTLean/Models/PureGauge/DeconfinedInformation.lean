/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.Interlacing
import LGTLean.Gauge.PathNodup
import LGTLean.Models.PureGauge.QuantumDouble
import LGTLean.Net.RegionRedundantInformation
import LGTLean.Realization.HaarHolonomy

/-!
# The topological term of a deconfined gauge theory, and its absence

Let `G` be a finite gauge group with the centre `Z`, on a finite lattice of any shape and dimension,
and `Ω` a normalized wave function of the configurations `g` of group elements on the links. For a
set `W` of vertices, the gauge transformation by `z ∈ Z` at the vertices in `W` multiplies the links
between `W` and its complement by `z` or `z⁻¹`: it is the closed 't Hooft loop around `W`. Let `A`,
`B`, `C` be disjoint sets of links that contain all links between `W` and its complement.

* `LGT.GroupElement.log_card_center_le_conditionalMutualInformation`, **the deconfined fixed
  point**: let `Ω` be invariant under these gauge transformations, and let there be a closed path
  that leaves `W` without a link in `A ∪ B` and comes back without a link in `B ∪ C`, with trivial
  holonomy in all configurations `g` with `Ω(g) ≠ 0`. Then **`I(A : C | B) ≥ log |Z|`**.
* This holds for every ground state of the quantum double of `G`, the gauge-invariant ground states
  of the magnetic Hamiltonian, if the path is contractible, in the sense that it has trivial
  holonomy in every flat configuration
  (`LGT.GroupElement.log_card_center_le_of_mem_quantumDoubleGroundSpace`), and there is a
  gauge-invariant state for which every closed path has trivial holonomy
  (`LGT.GroupElement.exists_gaugeInvariant_holonomy_eq_one`). For `G = ℤ_N` the
  bound is `log N` (`LGT.GroupElement.log_le_conditionalMutualInformation_zmod`).
* `LGT.GroupElement.exists_visible_centerCharge`, **the converse**: if `Ω` is invariant and
  `I(A : C | B) ≤ log |Z| - η`, then for some `z ≠ 1` every state `ψ` with a charge in `W`,
  `ψ(g) = ω ψ(z_W g)`, `|ω| ≤ 1`, differs from `Ω` on `A ∪ B` or on `B ∪ C`, by an amount that
  depends on `η`, `|Z|` and `|1 - ω|` only.
* `LGT.GroupElement.conditionalMutualInformation_electricVacuum`,
  `LGT.GroupElement.norm_one_sub_le_electricVacuum`, **the electric vacuum**, the ground state
  without magnetic energy: `I(A : C | B) = 0` for all regions, and every charge is seen,
  `|1 - ω| ≤ δ₁ + δ₂`.

The regions need not form an annulus, and nothing is assumed about their size. In the application
`A ∪ B ∪ C` is an annulus around `W`, and `B` separates `A` from `C`. Such regions on the torus are
in `LGTLean/Examples/TorusDeconfinedInformation.lean`.

*Proof.* The 't Hooft loop is the product of its parts on `C` and on `A ∪ B`. The path passes the
part on `C` once, so in `⟨Ω, K T_C(z) Ω⟩`, with `K` on `B`, the holonomies on the two sides differ
by `z^{±1}`, and the expectation value is zero for `z ≠ 1`. So
`LGTLean/Net/RegionRedundantInformation.lean` applies.
-/

open Matrix ManyBody Entropy
open scoped InnerProductSpace IsMulCommutative

noncomputable section

namespace LGT

namespace GroupElement

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E] {G : Type*} [Group G]
  [Fintype G] [DecidableEq G] {Λ : Lattice V E}

/-! ### Translations of the links of a region -/

/-- The operator `ψ(x) ↦ ψ(c⁻¹ x)` on the links of a region. -/
def shiftMatrix (R : Finset E) (c : E → G) :
    Matrix (RegionConfig (fun _ : E ↦ G) R) (RegionConfig (fun _ : E ↦ G) R) ℂ :=
  .of fun x y ↦ if y = fun e ↦ (c e.val)⁻¹ * x e then 1 else 0

/-- The translation of a configuration on the links of a region. -/
def shiftOn (R : Finset E) (c g : E → G) : E → G :=
  fun e ↦ if e ∈ R then (c e)⁻¹ * g e else g e

theorem place_shiftMatrix_apply (R : Finset E) (c : E → G)
    (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (g : E → G) :
    toEuclideanLin (place R (shiftMatrix R c)) ψ g = ψ (shiftOn R c g) := by
  change (place R (shiftMatrix R c) *ᵥ WithLp.ofLp ψ) g = _
  rw [place_mulVec_apply]
  simp only [shiftMatrix, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine congrArg _ (funext fun e ↦ ?_)
  by_cases h : e ∈ R <;> simp [shiftOn, h, Equiv.piEquivPiSubtypeProd]

/-! ### Closed 't Hooft loops -/

variable (Λ) in
/-- The translation of the links by the gauge transformation `z` at the vertices in `W`: `z` on the
links that leave `W`, `z⁻¹` on those that enter it, and one on the others. -/
def loopConfig (W : Finset V) (z : Subgroup.center G) (e : E) : Subgroup.center G :=
  (if Λ.src e ∈ W then z else 1) * (if Λ.dst e ∈ W then z else 1)⁻¹

omit [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- The translation is a gauge transformation. -/
theorem gaugeAct_center (W : Finset V) (z : Subgroup.center G) (g : E → G) :
    gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g =
      fun e ↦ (loopConfig Λ W z e : G) * g e := by
  funext e
  have h (x : Subgroup.center G) : (x : G) * g e = g e * x :=
    (Subgroup.mem_center_iff.1 x.property (g e)).symm
  have h1 : (if Λ.dst e ∈ W then (z : G) else 1) = ((if Λ.dst e ∈ W then z else 1 :
      Subgroup.center G) : G) := by split_ifs <;> rfl
  have h2 : (if Λ.src e ∈ W then (z : G) else 1) = ((if Λ.src e ∈ W then z else 1 :
      Subgroup.center G) : G) := by split_ifs <;> rfl
  rw [gaugeAct, h1, h2, loopConfig, mul_assoc, ← Subgroup.coe_inv, ← h, ← mul_assoc,
    Subgroup.coe_mul]

omit [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem loopConfig_eq_one {W : Finset V} {e : E} (h : e ∉ Λ.crossing W) (z : Subgroup.center G) :
    loopConfig Λ W z e = 1 := by
  rw [Lattice.mem_crossing, not_not] at h
  by_cases h1 : Λ.src e ∈ W
  · simp [loopConfig, h1, h.1 h1]
  · simp [loopConfig, h1, mt h.2 h1]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
/-- The holonomy of the product with a configuration of central elements. -/
theorem holonomy_center_mul (c : E → Subgroup.center G) (g : E → G) :
    ∀ {x y : V} (p : Λ.Path x y),
      p.holonomy (fun e ↦ (c e : G) * g e) = (p.holonomy c : Subgroup.center G) * p.holonomy g
  | _, _, .nil _ => by simp [Lattice.Path.holonomy]
  | _, _, .forward e p => by
    have h := Subgroup.mem_center_iff.1 (p.holonomy c).property (g e)
    simp only [Lattice.Path.holonomy, holonomy_center_mul c g p, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc (g e), h, mul_assoc]
  | _, _, .backward e p => by
    have h := Subgroup.mem_center_iff.1 (p.holonomy c).property (g e)⁻¹
    have h' := Subgroup.mem_center_iff.1 (c e)⁻¹.property (g e)⁻¹
    simp only [Lattice.Path.holonomy, holonomy_center_mul c g p, Subgroup.coe_mul,
      _root_.mul_inv_rev]
    rw [← Subgroup.coe_inv, h', mul_assoc, mul_assoc, ← mul_assoc (g e)⁻¹, h, mul_assoc]

omit [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem holonomy_loopConfig (W : Finset V) (z : Subgroup.center G) {x y : V} (p : Λ.Path x y) :
    p.holonomy (loopConfig Λ W z) = (if x ∈ W then z else 1) * (if y ∈ W then z else 1)⁻¹ := by
  have h1 : loopConfig Λ W z =
      gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then z else 1) (1 : E → Subgroup.center G) := by
    funext e
    simp [loopConfig, gaugeAct]
  rw [h1, holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one]

omit [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem loopConfig_mul (W : Finset V) (z w : Subgroup.center G) (e : E) :
    loopConfig Λ W (z * w) e = loopConfig Λ W z e * loopConfig Λ W w e := by
  unfold loopConfig
  rw [mul_mul_mul_comm, ← mul_inv]
  split_ifs <;> simp

omit [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem loopConfig_one (W : Finset V) (e : E) : loopConfig Λ W (1 : Subgroup.center G) e = 1 := by
  simp [loopConfig]

omit [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
theorem loopConfig_inv (W : Finset V) (z : Subgroup.center G) (e : E) :
    loopConfig Λ W z⁻¹ e = (loopConfig Λ W z e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← loopConfig_mul, inv_mul_cancel, loopConfig_one])

omit [DecidableEq V] [Fintype E] in
private theorem shiftMatrix_mul (R : Finset E) (c d : E → Subgroup.center G) :
    shiftMatrix R (fun e ↦ (c e : G)) * shiftMatrix R (fun e ↦ (d e : G)) =
      shiftMatrix R fun e ↦ ((c e * d e : Subgroup.center G) : G) := by
  ext x y
  have h : (fun e : {e // e ∈ R} ↦ (((c e.val * d e.val : Subgroup.center G) : G))⁻¹ * x e) =
      fun e : {e // e ∈ R} ↦ (d e.val : G)⁻¹ * ((c e.val : G)⁻¹ * x e) := by
    funext e
    rw [Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc]
  rw [shiftMatrix, shiftMatrix, shiftMatrix, of_apply, h, Matrix.mul_apply]
  simp only [of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype G] in
private theorem conjTranspose_shiftMatrix (R : Finset E) (c : E → G) :
    (shiftMatrix R c)ᴴ = shiftMatrix R fun e ↦ (c e)⁻¹ := by
  ext x y
  have h : (x = fun e : {e // e ∈ R} ↦ (c e.val)⁻¹ * y e) ↔
      y = fun e : {e // e ∈ R} ↦ ((c e.val)⁻¹)⁻¹ * x e :=
    ⟨fun h ↦ by rw [h]; funext e; simp, fun h ↦ by rw [h]; funext e; simp⟩
  rw [conjTranspose_apply, shiftMatrix, shiftMatrix, of_apply, of_apply, apply_ite star, star_one,
    star_zero]
  exact if_congr h rfl rfl

omit [Fintype E] in
/-- **The parts of a closed 't Hooft loop form a representation of the centre**, on every set of
links. -/
theorem isUnitaryFamily_shiftMatrix (R : Finset E) (W : Finset V) (s : ℤˣ) :
    IsUnitaryFamily fun z : Additive (Subgroup.center G) ↦
      shiftMatrix R fun e ↦ (loopConfig Λ W (z.toMul ^ (s : ℤ)) e : G) where
  zero := by
    ext x y
    simp only [toMul_zero, _root_.one_zpow, loopConfig_one, shiftMatrix, of_apply,
      OneMemClass.coe_one, inv_one, one_mul, Matrix.one_apply, eq_comm]
  add z w := by
    simp only [toMul_add, mul_zpow, loopConfig_mul, shiftMatrix_mul]
  star z := by
    rw [conjTranspose_shiftMatrix]
    simp only [toMul_neg, _root_.inv_zpow, loopConfig_inv, Subgroup.coe_inv]

/-! ### The 't Hooft loop as a product -/

section Regions

variable {A B C : Finset E} {W : Finset V}

/-- **A gauge transformation at the vertices in `W` is a product over the regions.** A wave function
with `ψ(g) = ω ψ(z_W g)` satisfies `T_C(z) ψ = ω T_{AB}(z)⁻¹ ψ`. -/
theorem place_shiftMatrix_eq (hC : Disjoint (A ∪ B) C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {z : Subgroup.center G} {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} {ω : ℂ}
    (h : ∀ g : E → G, ψ g = ω * ψ (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g)) :
    toEuclideanLin (place C (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) ψ =
      ω • toEuclideanLin (place (A ∪ B)
        (shiftMatrix (A ∪ B) fun e ↦ (loopConfig Λ W z⁻¹ e : G))) ψ := by
  ext g
  rw [PiLp.smul_apply, place_shiftMatrix_apply, place_shiftMatrix_apply, h, gaugeAct_center,
    smul_eq_mul]
  refine congrArg (fun g' ↦ ω * ψ g') (funext fun e ↦ ?_)
  by_cases h1 : e ∈ C
  · have h2 : e ∉ A ∪ B := fun h2 ↦ Finset.disjoint_left.1 hC h2 h1
    simp [shiftOn, h1, h2]
  · by_cases h2 : e ∈ A ∪ B
    · simp [shiftOn, h1, h2, loopConfig_inv]
    · have h3 : e ∉ Λ.crossing W := fun h3 ↦ by
        rcases Finset.mem_union.1 (hW h3) with h4 | h4
        exacts [h2 h4, h1 h4]
      simp [shiftOn, h1, h2, loopConfig_eq_one h3]

/-- **An 't Hooft line that a trivial Wilson loop passes once has no correlation with `B`.** -/
theorem inner_place_shiftMatrix_eq_zero {z : Subgroup.center G} (hz : z ≠ 1)
    (hW : Λ.crossing W ⊆ A ∪ B ∪ C) {x y : V} (hx : x ∈ W) (hy : y ∉ W) (p : Λ.Path x y)
    (q : Λ.Path y x) (hp : Disjoint p.links (A ∪ B)) (hq : Disjoint q.links (B ∪ C))
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)}
    (hflat : ∀ g, Ω g ≠ 0 → (p.append q).holonomy g = 1)
    (K : Matrix (RegionConfig (fun _ : E ↦ G) B) (RegionConfig (fun _ : E ↦ G) B) ℂ) :
    ⟪Ω, toEuclideanLin (place B K) (toEuclideanLin (place C
      (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω)⟫_ℂ = 0 := by
  classical
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  by_cases h1 : Ω g = 0
  · rw [h1]; simp
  suffices h : toEuclideanLin (place B K) (toEuclideanLin (place C
      (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω) g = 0 by rw [h]; simp
  set φ := toEuclideanLin (place C (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω with hφ
  change (place B K *ᵥ WithLp.ofLp φ) g = 0
  rw [place_mulVec_apply]
  refine Finset.sum_eq_zero fun a _ ↦ mul_eq_zero_of_right _ ?_
  set g' : E → G := (cutEquiv (fun _ : E ↦ G) B).symm (a, (cutEquiv (fun _ : E ↦ G) B g).2) with hg'
  have hout (e) (he : e ∉ B) : g' e = g e := by simp [hg', Equiv.piEquivPiSubtypeProd, he]
  change φ g' = 0
  rw [hφ, place_shiftMatrix_apply]
  by_contra h2
  -- the holonomies of the two configurations
  have h3 := hflat _ h2
  have h4 := hflat g h1
  rw [Lattice.Path.holonomy_append] at h3 h4
  have hmem {x y : V} (p : Λ.Path x y) {e : E} (he : e ∈ p.linkList) : e ∈ p.links := by
    rw [p.links_eq_toFinset_linkList]; exact List.mem_toFinset.2 he
  have h5 : q.holonomy (shiftOn C (fun e ↦ (loopConfig Λ W z e : G)) g') = q.holonomy g :=
    q.holonomy_congr fun e he ↦ by
      have h6 := Finset.disjoint_left.1 hq (hmem q he)
      rw [Finset.mem_union, not_or] at h6
      rw [shiftOn, ite_eq_right h6.2, hout e h6.1]
  have h7 : p.holonomy (shiftOn C (fun e ↦ (loopConfig Λ W z e : G)) g') =
      ((p.holonomy (loopConfig Λ W z⁻¹) : Subgroup.center G) : G) * p.holonomy g := by
    rw [← holonomy_center_mul]
    refine p.holonomy_congr fun e he ↦ ?_
    have h6 := Finset.disjoint_left.1 hp (hmem p he)
    have h8 := hout e fun h ↦ h6 (Finset.mem_union_right _ h)
    by_cases h9 : e ∈ C
    · rw [shiftOn, ite_eq_left h9, h8, loopConfig_inv, Subgroup.coe_inv]
    · have h10 : e ∉ Λ.crossing W := fun h10 ↦ by
        rcases Finset.mem_union.1 (hW h10) with h11 | h11
        exacts [h6 h11, h9 h11]
      rw [shiftOn, ite_eq_right h9, h8, loopConfig_eq_one h10, OneMemClass.coe_one, one_mul]
  rw [h5, h7, mul_assoc, h4, mul_one, holonomy_loopConfig, ite_eq_left hx, ite_eq_right hy, inv_one,
    mul_one] at h3
  exact hz (inv_eq_one.1 (Subtype.ext h3))

omit [Fintype E] [DecidableEq E] [Fintype G] in
private theorem zpow_loop (z : Additive (Subgroup.center G)) :
    (shiftMatrix C fun e ↦ (loopConfig Λ W (z.toMul ^ ((1 : ℤˣ) : ℤ)) e : G)) =
        shiftMatrix C (fun e ↦ (loopConfig Λ W z.toMul e : G)) ∧
      (shiftMatrix C fun e ↦ (loopConfig Λ W (z.toMul ^ ((-1 : ℤˣ) : ℤ)) e : G)) =
        shiftMatrix C (fun e ↦ (loopConfig Λ W z.toMul⁻¹ e : G)) := by
  constructor <;> simp

/-- **The deconfined fixed point has a topological term.** Let `W` be a set of vertices and `A`,
`B`, `C` disjoint sets of links that contain all links between `W` and its complement. Let the
normalized wave function `Ω` be invariant under the gauge transformations by the elements of the
centre of `G` at the vertices in `W`. Let `p` be a path that leaves `W`, without a link in `A ∪ B`,
and `q` one that comes back to the first vertex of `p`, without a link in `B ∪ C`, such that the
closed path has trivial holonomy in every configuration `g` with `Ω(g) ≠ 0`. Then
`I(A : C | B) ≥ log |Z(G)|`. -/
theorem log_card_center_le_conditionalMutualInformation (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ (z : Subgroup.center G) (g : E → G),
      Ω (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g) = Ω g)
    {x y : V} (hx : x ∈ W) (hy : y ∉ W) (p : Λ.Path x y) (q : Λ.Path y x)
    (hp : Disjoint p.links (A ∪ B)) (hq : Disjoint q.links (B ∪ C))
    (hflat : ∀ g, Ω g ≠ 0 → (p.append q).holonomy g = 1) :
    Real.log (Nat.card (Subgroup.center G)) ≤
      conditionalMutualInformation (fun _ : E ↦ G) Ω A C B := by
  classical
  have hC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have _ : Fintype (Additive (Subgroup.center G)) := Fintype.ofFinite _
  have h1 := log_card_le_conditionalMutualInformation (β := fun _ : E ↦ G) (Ω := Ω) hAB hAC hBC
    (isUnitaryFamily_shiftMatrix (Λ := Λ) C W 1)
    (isUnitaryFamily_shiftMatrix (Λ := Λ) (A ∪ B) W (-1))
    hΩ (fun z ↦ by
      rw [(zpow_loop z).1, (zpow_loop z).2, place_shiftMatrix_eq (ω := 1) hC hW fun g ↦ by
        rw [hinv, one_mul], one_smul])
    fun z hz K ↦ by
      rw [(zpow_loop z).1]
      exact inner_place_shiftMatrix_eq_zero (fun h ↦ hz (Additive.toMul.injective h)) hW hx hy p q
        hp hq hflat K
  rwa [← Nat.card_eq_fintype_card] at h1

/-- **Without the topological term every charge of some central element can be seen.** Let the
normalized wave function `Ω` be invariant under the gauge transformations by the centre at the
vertices in `W`, and let `I(A : C | B) ≤ log |Z(G)| - η`, `η ≥ 0`. Then there is `z ≠ 1` in the
centre such that every `ψ` with `ψ(g) = ω ψ(z_W g)` for all `g`, `|ω| ≤ 1`, that is, with the charge
`ω` in `W`, satisfies `η² |1 - ω| ≤ 8 (|Z| - 1) log(e |Z|)² (δ₁ + δ₂)`, with the trace norms `δ₁`
and `δ₂` of the differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`. -/
theorem exists_visible_centerCharge [Nontrivial (Subgroup.center G)] (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ (z : Subgroup.center G) (g : E → G),
      Ω (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g) = Ω g) {η : ℝ} (hη : 0 ≤ η)
    (hI : conditionalMutualInformation (fun _ : E ↦ G) Ω A C B ≤
      Real.log (Nat.card (Subgroup.center G)) - η) :
    ∃ z : Subgroup.center G, z ≠ 1 ∧
      ∀ (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)) (ω : ℂ), ‖ω‖ ≤ 1 →
        (∀ g : E → G, ψ g =
          ω * ψ (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g)) →
        η ^ 2 * ‖1 - ω‖ ≤ 8 * (Nat.card (Subgroup.center G) - 1) *
          Real.log (Real.exp 1 * Nat.card (Subgroup.center G)) ^ 2 * annulusDistance A B C Ω ψ := by
  classical
  have hC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  have _ : Fintype (Additive (Subgroup.center G)) := Fintype.ofFinite _
  have hcard : Fintype.card (Additive (Subgroup.center G)) = Nat.card (Subgroup.center G) :=
    Nat.card_eq_fintype_card.symm
  obtain ⟨z, hz, H⟩ := exists_visible_charge (β := fun _ : E ↦ G) (Ω := Ω) hAB hAC hBC
    (isUnitaryFamily_shiftMatrix (Λ := Λ) C W 1)
    (isUnitaryFamily_shiftMatrix (Λ := Λ) (A ∪ B) W (-1))
    hΩ (fun z ↦ by
      rw [(zpow_loop z).1, (zpow_loop z).2, place_shiftMatrix_eq (ω := 1) hC hW fun g ↦ by
        rw [hinv, one_mul], one_smul]) hη (by rwa [hcard])
  refine ⟨z.toMul, fun h ↦ hz (Additive.toMul.injective h), fun ψ ω hω hψ ↦ ?_⟩
  have h1 := H ψ ω hω (by
    rw [(zpow_loop z).1, (zpow_loop z).2]
    exact place_shiftMatrix_eq hC hW hψ)
  rwa [hcard] at h1

/-- **If the 't Hooft lines have definite values, every charge can be seen.** Let `Ω` be invariant
under the parts of the 't Hooft loop around `W` on every set of links. Then every `ψ` with
`ψ(g) = ω ψ(z_W g)`, `|ω| ≤ 1`, satisfies `|1 - ω| ≤ δ₁ + δ₂`, with the trace norms `δ₁` and `δ₂` of
the differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`. -/
theorem norm_one_sub_le_of_centerCharge (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)} (hΩ : ‖Ω‖ = 1) {z : Subgroup.center G}
    (hinv : ∀ {w : Subgroup.center G} (R : Finset E),
      toEuclideanLin (place R (shiftMatrix R fun e ↦ (loopConfig Λ W w e : G))) Ω = Ω)
    {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : ∀ g : E → G, ψ g =
      ω * ψ (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g)) :
    ‖1 - ω‖ ≤ annulusDistance A B C Ω ψ := by
  have hC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  obtain ⟨z', rfl⟩ := (Additive.toMul (α := Subgroup.center G)).surjective z
  have h4 := place_shiftMatrix_eq hC hW hψ
  rw [← (zpow_loop z').1, ← (zpow_loop z').2] at h4
  have h5 := isUnitaryFamily_shiftMatrix (G := G) (Λ := Λ) C W 1
  have h6 := isUnitaryFamily_shiftMatrix (G := G) (Λ := Λ) (A ∪ B) W (-1)
  have h7 := norm_one_sub_le_of_charge (Ω := Ω) (ψ := ψ) (ω := ω) (z := z') hAB hAC hBC h5 h6 hΩ
  have h8 := hinv (w := z'.toMul ^ ((1 : ℤˣ) : ℤ)) C
  have h9 := hinv (w := z'.toMul ^ ((-1 : ℤˣ) : ℤ)) (A ∪ B)
  exact h7 (h8.trans h9.symm) h8 hω h4

/-- **A charge is seen as well as the 't Hooft line has a mean value.** Let `Ω` be invariant under
the gauge transformation by `z` in the centre at the vertices in `W`. Then every `ψ` with
`ψ(g) = ω ψ(z_W g)`, `|ω| ≤ 1`, satisfies `|1 - ω| |⟨Ω, T_C(z) Ω⟩| ≤ δ₁ + δ₂`, with the trace norms
`δ₁` and `δ₂` of the differences of the states of `Ω` and `ψ` on `A ∪ B` and on `B ∪ C`. -/
theorem norm_one_sub_mul_norm_inner_le_of_centerCharge (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G)} {z : Subgroup.center G}
    (hinv : ∀ g : E → G,
      Ω (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g) = Ω g)
    {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : ∀ g : E → G, ψ g =
      ω * ψ (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g)) :
    ‖1 - ω‖ * ‖⟪Ω, toEuclideanLin (place C
      (shiftMatrix C fun e ↦ (loopConfig Λ W z e : G))) Ω⟫_ℂ‖ ≤ annulusDistance A B C Ω ψ := by
  have hC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.2 ⟨hAC, hBC⟩
  obtain ⟨z', rfl⟩ := (Additive.toMul (α := Subgroup.center G)).surjective z
  have h4 := place_shiftMatrix_eq hC hW hψ
  have h5 := place_shiftMatrix_eq (ω := 1) hC hW fun g ↦ by rw [hinv, one_mul]
  rw [one_smul] at h5
  rw [← (zpow_loop z').1, ← (zpow_loop z').2] at h4 h5
  rw [← (zpow_loop z').1]
  have h6 := isUnitaryFamily_shiftMatrix (G := G) (Λ := Λ) C W 1
  have h7 := isUnitaryFamily_shiftMatrix (G := G) (Λ := Λ) (A ∪ B) W (-1)
  have h8 := norm_one_sub_mul_norm_inner_le (Ω := Ω) (ψ := ψ) (ω := ω) (z := z') hAB hAC hBC h6 h7
  exact h8 h5 hω h4

end Regions

/-! ### Ground states of the quantum double -/

section QuantumDouble

variable {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {A B C : Finset E} {W : Finset V}

/-- The wave function of a state of the pure gauge theory, as a vector of the Hilbert space. -/
def linkVector [Finite V] (ψ : PureState ℂ G V E) : EuclideanSpace ℂ (Config fun _ : E ↦ G) :=
  WithLp.toLp 2 fun g ↦ (pureBasis ℂ G V E).repr ψ (fun _ ↦ (), g)

/-- **Every ground state of the quantum double has the topological term** `log |Z(G)|`, if the
closed path `p q` has trivial holonomy in every flat configuration, for example the boundary of a
plaquette or of a disc. The quantum double is the space of the gauge-invariant ground states of the
magnetic Hamiltonian (`LGT.GroupElement.quantumDoubleGroundSpace`). -/
theorem log_card_center_le_of_mem_quantumDoubleGroundSpace [Fintype V] (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {ψ : PureState ℂ G V E} (hψ : ψ ∈ quantumDoubleGroundSpace ℂ G Λ plaq)
    (hψ1 : ‖linkVector ψ‖ = 1) {x y : V} (hx : x ∈ W) (hy : y ∉ W) (p : Λ.Path x y)
    (q : Λ.Path y x) (hp : Disjoint p.links (A ∪ B)) (hq : Disjoint q.links (B ∪ C))
    (hflat : ∀ g : E → G, IsFlat plaq g → (p.append q).holonomy g = 1) :
    Real.log (Nat.card (Subgroup.center G)) ≤
      conditionalMutualInformation (fun _ : E ↦ G) (linkVector ψ) A C B := by
  obtain ⟨h1, h2⟩ := (mem_quantumDoubleGroundSpace_iff ℂ plaq ψ).1 hψ
  exact log_card_center_le_conditionalMutualInformation hAB hAC hBC hW hψ1
    (fun z g ↦ h2 _ (fun _ ↦ (), g)) hx hy p q hp hq fun g hg ↦ hflat g (h1 _ hg)

omit [DecidableEq V] [DecidableEq G] in
variable (G Λ) in
/-- **There is a gauge-invariant state without flux**: a normalized gauge-invariant wave function
that vanishes unless the holonomies of all closed paths are trivial. It satisfies the hypotheses of
`LGT.GroupElement.log_card_center_le_conditionalMutualInformation` for all regions and paths. -/
theorem exists_gaugeInvariant_holonomy_eq_one :
    ∃ Ω : EuclideanSpace ℂ (Config fun _ : E ↦ G), ‖Ω‖ = 1 ∧
      (∀ (k : V → G) (g : E → G), Ω (gaugeAct (Λ := Λ) k g) = Ω g) ∧
      ∀ g, Ω g ≠ 0 → ∀ {x : V} (p : Λ.Path x x), p.holonomy g = 1 := by
  classical
  set f : EuclideanSpace ℂ (Config fun _ : E ↦ G) := WithLp.toLp 2 fun g ↦
    if ∃ k : V → G, g = gaugeAct (Λ := Λ) k 1 then 1 else 0 with hf
  have hf1 : f 1 = 1 := by
    rw [hf]
    exact ite_eq_left ⟨1, by rw [gaugeAct_one]⟩
  have hf0 : ‖f‖ ≠ 0 := fun h ↦ by
    rw [norm_eq_zero.1 h] at hf1
    exact zero_ne_one hf1
  have hinv (k : V → G) (g : E → G) : f (gaugeAct (Λ := Λ) k g) = f g := by
    rw [hf]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨k', h⟩
      refine ⟨k⁻¹ * k', ?_⟩
      rw [← gaugeAct_gaugeAct, ← h, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
    · rintro ⟨k', rfl⟩
      exact ⟨k * k', gaugeAct_gaugeAct _ _ _⟩
  have hinv' (k : V → G) (g : E → G) :
      (((‖f‖⁻¹ : ℝ) : ℂ) • f) (gaugeAct (Λ := Λ) k g) = (((‖f‖⁻¹ : ℝ) : ℂ) • f) g := by
    rw [PiLp.smul_apply, PiLp.smul_apply, hinv]
  have hnorm : ‖((‖f‖⁻¹ : ℝ) : ℂ) • f‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hf0]
  refine ⟨((‖f‖⁻¹ : ℝ) : ℂ) • f, hnorm, hinv', fun g hg _ p ↦ ?_⟩
  have h1 : ∃ k : V → G, g = gaugeAct (Λ := Λ) k 1 := by
    by_contra h
    refine hg ?_
    rw [PiLp.smul_apply, hf]
    exact smul_eq_zero_of_right _ (ite_eq_right h)
  obtain ⟨k, rfl⟩ := h1
  rw [holonomy_gaugeAct, Lattice.Path.holonomy_one, mul_one, mul_inv_cancel]

end QuantumDouble

/-- **`ℤ_N` at the deconfined fixed point**: `I(A : C | B) ≥ log N`. -/
theorem log_le_conditionalMutualInformation_zmod {N : ℕ} [NeZero N] {A B C : Finset E}
    {W : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {Ω : EuclideanSpace ℂ (Config fun _ : E ↦ Multiplicative (ZMod N))} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ (k : V → Multiplicative (ZMod N)) (g : E → Multiplicative (ZMod N)),
      Ω (gaugeAct (Λ := Λ) k g) = Ω g)
    {x y : V} (hx : x ∈ W) (hy : y ∉ W) (p : Λ.Path x y) (q : Λ.Path y x)
    (hp : Disjoint p.links (A ∪ B)) (hq : Disjoint q.links (B ∪ C))
    (hflat : ∀ g, Ω g ≠ 0 → (p.append q).holonomy g = 1) :
    Real.log N ≤ conditionalMutualInformation (fun _ : E ↦ Multiplicative (ZMod N)) Ω A C B := by
  have h1 := log_card_center_le_conditionalMutualInformation hAB hAC hBC hW hΩ
    (fun z g ↦ hinv _ g) hx hy p q hp hq hflat
  have h2 : Nat.card (Subgroup.center (Multiplicative (ZMod N))) = N := by
    rw [CommGroup.center_eq_top, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  rwa [h2] at h1

/-! ### The electric vacuum -/

section ElectricVacuum

variable (E G) in
/-- **The electric vacuum**: the constant wave function, normalized. -/
def electricVacuum : EuclideanSpace ℂ (Config fun _ : E ↦ G) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (Fintype.card (E → G)))⁻¹ : ℝ) : ℂ)

omit [DecidableEq G] in
theorem norm_electricVacuum : ‖electricVacuum E G‖ = 1 := by
  have h : (0 : ℝ) < Fintype.card (E → G) := by exact_mod_cast Fintype.card_pos
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [electricVacuum, Complex.norm_real, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
    Real.sq_sqrt h.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ h.ne'

/-- The electric vacuum is a product state. -/
theorem regionEntropy_electricVacuum (R : Finset E) :
    regionEntropy (X := fun _ : E ↦ G) (electricVacuum E G) R = 0 := by
  refine vonNeumannEntropy_eq_zero_of_rank_le_one (regionState_posSemidef R _)
    (trace_regionState_eq_one norm_electricVacuum) ?_
  have h : regionState (X := fun _ : E ↦ G) (electricVacuum E G) R =
      vecMulVec (fun _ ↦ ∑ _y : ComplConfig (fun _ : E ↦ G) R,
        (((Real.sqrt (Fintype.card (E → G)))⁻¹ : ℝ) : ℂ) *
          star (((Real.sqrt (Fintype.card (E → G)))⁻¹ : ℝ) : ℂ)) fun _ ↦ 1 := by
    ext a b
    rw [regionState, regionMatrix_apply, vecMulVec_apply, mul_one]
    rfl
  rw [h]
  exact rank_vecMulVec_le _ _

/-- **The electric vacuum has no topological term**, for any three sets of links. -/
theorem conditionalMutualInformation_electricVacuum (A B C : Finset E) :
    conditionalMutualInformation (fun _ : E ↦ G) (electricVacuum E G) A C B = 0 := by
  simp [conditionalMutualInformation, regionEntropy_electricVacuum]

/-- The electric vacuum is invariant under all translations. -/
theorem place_shiftMatrix_electricVacuum (R : Finset E) (c : E → G) :
    toEuclideanLin (place R (shiftMatrix R c)) (electricVacuum E G) = electricVacuum E G := by
  ext g
  rw [place_shiftMatrix_apply]
  rfl

/-- **In the electric vacuum every charge can be seen.** For every `z` in the centre and every `ψ`
with `ψ(g) = ω ψ(z_W g)`, `|ω| ≤ 1`, that is, with the charge `ω` in `W`, the trace norms of the
differences of the states on `A ∪ B` and on `B ∪ C` have at least the sum `|1 - ω|`, for all
disjoint `A`, `B`, `C` that contain the links between `W` and its complement. -/
theorem norm_one_sub_le_electricVacuum {A B C : Finset E} {W : Finset V} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) (hW : Λ.crossing W ⊆ A ∪ B ∪ C)
    {z : Subgroup.center G} {ψ : EuclideanSpace ℂ (Config fun _ : E ↦ G)} {ω : ℂ} (hω : ‖ω‖ ≤ 1)
    (hψ : ∀ g : E → G, ψ g =
      ω * ψ (gaugeAct (Λ := Λ) (fun v ↦ if v ∈ W then (z : G) else 1) g)) :
    ‖1 - ω‖ ≤ annulusDistance A B C (electricVacuum E G) ψ :=
  norm_one_sub_le_of_centerCharge hAB hAC hBC hW norm_electricVacuum
    (fun R ↦ place_shiftMatrix_electricVacuum R _) hω hψ

end ElectricVacuum

end GroupElement

end LGT

end
