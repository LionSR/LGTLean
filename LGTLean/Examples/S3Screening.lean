/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.D3
import LGTLean.Models.SU2Lattice.FluxTubeMinimal

/-!
# Example: screening of a charge of `S₃` by a loop of flux

`LGT.RepBasis.exists_eigenvalue_eq_and_le` (`LGTLean/Models/SU2Lattice/FluxTubeMinimal.lean`)
proves that the flux tube minimizes the electric energy between two static charges, the
assertion "the minimal energy is obtained for the direct line" of arXiv:1503.02312v2, line 1136:
every eigenvalue of `H_E = Σ_e f(J_e)` in the sector of the two charges is at least
`c (φ(y) - φ(x))`, for every potential `φ` of slope at most one. Its hypothesis is an element `z`
of the gauge group acting as a scalar on every block of the representation basis and by a scalar
`ω ≠ 1` on the charge at `x`: a central element under which the charge is not neutral. This
file shows that the hypothesis cannot be replaced by the nontriviality of the charge.

The gauge group is `S₃ ≅ D₃` (`DihedralGroup 3`), whose irreducible representations are the
trivial one, the sign and the two-dimensional one `r` (`LGT.D3.rep`), the blocks of the
representation basis (`LGT.S3Screening.irrepRep`). The representation `r` is self-dual and
`r ⊗ r ⊗ r` contains the trivial representation, so a loop of flux `r` through a vertex can absorb
a charge `r` there. On a finite lattice with static charges `r` at `x` and `y` and a set `T` of
links forming disjoint loops, one through each charge (every vertex lies on zero or two links of
`T`, the charges on two), the gauge average of a product state with the block `r` on the links of
`T` and the trivial block elsewhere is a nonzero gauge-invariant eigenvector of `H_E` with the
eigenvalue `Σ_e f(r e)`, which is `|T| f(r)` when `f` vanishes on the trivial representation
(`LGT.S3Screening.hasEigenvector_screenedState`). It does not depend on the distance of the
charges.

On the square lattice on the rectangle of `(k + 4) × (l + 2)` vertices, with the charges at the
two lower corners and `T` the links of the two end plaquettes, the eigenvalue is `8 f(r)` while
the horizontal coordinate, a potential of slope at most one, differs by `k + 3` between the
charges (`LGT.S3Screening.screenedState_rectangle`). So for no `c > 0` does the conclusion of
the flux-tube bound hold on the whole family (`LGT.S3Screening.not_forall_le_eigenvalue`). The
ingredient that fails is the centre: `D₃` has trivial centre, and only the identity acts on `r`
as a scalar (`LGT.S3Screening.center_eq_bot`, `LGT.S3Screening.eq_one_of_rep_eq_smul_one`), so
the element `z` of the bound acts trivially on the charge, `ω = 1`
(`LGT.S3Screening.eq_one_of_matterEmb_charge`). Flux of trivial `N`-ality can be screened.

## The argument

For a finite group the gauge average `Ψ = Σ_k Θ_k Ψ₀` over the gauge transformations
`k : V → G` of a state `Ψ₀` is gauge invariant (`LGT.RepBasis.gauge_gaugeAverage`); if `Ψ₀` lies
in one configuration `r` of representations, so does `Ψ`, which is then an eigenvector of `H_E`
with the energy of `r` (`LGT.RepBasis.electric_gaugeAverage`). It is nonzero if one product
functional does not vanish on it. For a product state with the matrix unit `E_{ii}` on every
link and the functional reading the entry `(i, i)`, the gauge transformation `k` multiplies the
value of the link `e` by `D(k(src e)⁻¹)_{ii} D(k(dst e))_{ii}`, a product of a function of the
source and a function of the target. The value of the functional on `Ψ` is therefore a product
over the vertices of sums over the group, of the matter factor times one factor for every link
of `T` at the vertex (`LGT.RepBasis.tensorFunctional_gaugeAverage`). For `D₃` these sums are
integers, computed by `decide` (`LGT.S3Screening.vertexSum_ne_zero`): with the entry `(0, 0)` of
`r` on the loops, the sum is `6` at a vertex off the loops, `4`, `3`, `4` at a vertex with two,
one or no links of `T` leaving it, and `1` at a charge (with the matter index `1` at a charge
that no link of `T` leaves).

The generic declarations of the first section (the gauge average, the entry functional and the
product formula, `LGT.Matter.static`) mention no specific group; they belong next to
`LGT.RepBasis.configProj` and `LGT.Matter`, and are stated here until a second use settles them.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1095–1157, in particular line 1136
and lines 1150–1157 (`E₀ = (g²/2) C₂(r) R`); the source treats `U(1)` and `SU(2)`. The group `D₃`
and its two-dimensional representation: Zohar and Burrello, arXiv:1409.3085v2, lines 645–678.
The screening example is ours; it is the finite-group analogue of the screening of adjoint
charges by gluons.

## Main definitions

* `LGT.RepBasis.gaugeAverage` — the average of a state over the gauge group of a finite group.
* `LGT.Matter.static` — a static charge in a representation `Q`.
* `LGT.S3Screening.irrepRep` — the irreducible representations of `D₃`.
* `LGT.S3Screening.screenedState` — the charges `r` at `x` and `y` bound by loops of flux `r`.

## Main results

* `LGT.RepBasis.tensorFunctional_gaugeAverage` — a product functional on the gauge average of a
  product state.
* `LGT.S3Screening.hasEigenvector_screenedState` — on any finite lattice, the screened state is
  a nonzero gauge-invariant eigenvector of `H_E` with the energy of the loops.
* `LGT.S3Screening.screenedState_rectangle` — on the rectangle, eigenvalue `8 f(r)` at distance
  `k + 3`.
* `LGT.S3Screening.not_forall_le_eigenvalue` — **the flux-tube bound fails for `S₃`**.
* `LGT.S3Screening.center_eq_bot`, `LGT.S3Screening.eq_one_of_matterEmb_charge` — no central
  element acts nontrivially on the charge.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] [Fintype G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {n : Type*} [Fintype n] [DecidableEq n] {Dj : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (C : Coupling D Dj) (matter : ∀ v, Matter Dj (Module.End ℂ (MM v)))

/-- The average of a state over the gauge group `V → G` of a finite group. -/
def gaugeAverage (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :
    (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d) :=
  ∑ k : V → G, ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge k :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) Ψ

/-- The gauge average is gauge invariant. -/
theorem gauge_gaugeAverage (h : V → G) (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :
    ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge h :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) (gaugeAverage Λ C matter Ψ) =
      gaugeAverage Λ C matter Ψ := by
  rw [gaugeAverage, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k ↦ ?_
  rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul]
  rfl

/-- The gauge average of a state in the configuration `r` of representations is in the same
configuration, so it is an eigenvector of the electric term with the energy `Σ_e f(r e)`. -/
theorem electric_gaugeAverage (f : ι → ℂ) (r : E → ι)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)} (hΨ : configProj d MM r Ψ = Ψ) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ electric f)
        (gaugeAverage Λ C matter Ψ) = (∑ e, f (r e)) • gaugeAverage Λ C matter Ψ := by
  have hP : configProj d MM r (gaugeAverage Λ C matter Ψ) = gaugeAverage Λ C matter Ψ := by
    rw [gaugeAverage, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Module.End.mul_apply, ← (commute_gauge_configProj Λ C matter r k).eq,
      Module.End.mul_apply, hΨ]
  rw [← hP, ← Module.End.mul_apply, (electric_mul_configProj Λ C matter f r).1,
    LinearMap.smul_apply, hP]

omit [Fintype G] [∀ J, Fintype (d J)] in
variable (d) in
/-- The functional reading the diagonal entry `i` of the block `J` of a link state. -/
def entryFunctional (J : ι) (i : d J) : Module.Dual ℂ (Space d) where
  toFun Ψ := Ψ J i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The entry functional reads the entry `(i, i)` of the block `J`. -/
@[simp]
theorem entryFunctional_apply (J : ι) (i : d J) (Ψ : Space d) :
    entryFunctional d J i Ψ = Ψ J i i :=
  rfl

omit [Fintype G] in
/-- The entry `(i, i)` of the left and right translations of the matrix unit `E_{ii}` in the block
`J`: `D_J(g⁻¹)_{ii} D_J(h)_{ii}`. -/
theorem entryFunctional_leftRight (J : ι) (i : d J) (g h : G) :
    entryFunctional d J i ((C.gaugeLink.leftRight (g, h) : Module.End ℂ (Space d))
      (DFinsupp.single J (Matrix.single i i 1))) = D J g⁻¹ i i * D J h i i := by
  rw [entryFunctional_apply]
  simp only [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply, Coupling.gaugeLink,
    MonoidHom.coe_toHomUnits, leftHom_apply, rightHom_apply, DFinsupp.single_eq_same]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
    mul_ite]

omit [Group G] [Fintype G] [DecidableEq E] in
/-- A product over the links of a function of the endpoint `s e` regrouped over the vertices. -/
theorem prod_comp_eq_prod_fiberwise {M : Type*} [CommMonoid M] (s : E → V) (α : E → G → M)
    (k : V → G) : ∏ e, α e (k (s e)) = ∏ v, ∏ e with s e = v, α e (k v) := by
  rw [← Finset.prod_fiberwise Finset.univ s]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun e he ↦ ?_
  rw [(Finset.mem_filter.mp he).2]

/-- **A product functional on the gauge average of a product state** is a product over the vertices
of sums over the group: at every vertex, the matter factor times the factors `D(h⁻¹)_{ii}` of the
links leaving it and `D(h)_{ii}` of the links entering it. -/
theorem tensorFunctional_gaugeAverage (μ : ∀ v, Module.Dual ℂ (MM v)) (m : ∀ v, MM v)
    (r : E → ι) (o : ∀ e, d (r e)) :
    tensorFunctional μ (fun e ↦ entryFunctional d (r e) (o e))
      (gaugeAverage Λ C matter (PiTensorProduct.tprod ℂ m ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ DFinsupp.single (r e) (Matrix.single (o e) (o e) 1))) =
      ∏ v, ∑ h : G, μ v (((matter v).charge h : Module.End ℂ (MM v)) (m v)) *
        (∏ e with Λ.src e = v, D (r e) h⁻¹ (o e) (o e)) *
          ∏ e with Λ.dst e = v, D (r e) h (o e) (o e) := by
  rw [gaugeAverage, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [GaugeSystem.tensor_gauge_tprod, tensorFunctional_tprod]
  simp only [entryFunctional_leftRight, Finset.prod_mul_distrib]
  have hs : ∏ e, D (r e) (k (Λ.src e))⁻¹ (o e) (o e) =
      ∏ v, ∏ e with Λ.src e = v, D (r e) (k v)⁻¹ (o e) (o e) :=
    prod_comp_eq_prod_fiberwise Λ.src (fun e g ↦ D (r e) g⁻¹ (o e) (o e)) k
  have hd : ∏ e, D (r e) (k (Λ.dst e)) (o e) (o e) =
      ∏ v, ∏ e with Λ.dst e = v, D (r e) (k v) (o e) (o e) :=
    prod_comp_eq_prod_fiberwise Λ.dst (fun e g ↦ D (r e) g (o e) (o e)) k
  rw [hs, hd, mul_assoc]

end RepBasis

/-- **A static charge**: the matter space `ℂ^k` on which the gauge group acts by a representation
`Q`, with vanishing multiplets, so that no matter operator moves the charge. -/
def Matter.static {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ) :
    Matter Dj (Module.End ℂ (k → ℂ)) where
  charge := ((Matrix.toLinAlgEquiv' : Matrix k k ℂ ≃ₐ[ℂ] Module.End ℂ (k → ℂ)).toRingEquiv
    |>.toMonoidHom.comp Q).toHomUnits
  ψ := 0
  ψdag := 0
  charge_ψdag g := by
    ext a
    simp
  charge_ψ g := by
    ext a
    simp

/-- A static charge acts on `ℂ^k` by its representation matrix. -/
theorem Matter.static_charge_apply {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (Dj : G →* Matrix n n ℂ) {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ)
    (g : G) (w : k → ℂ) :
    ((Matter.static Dj Q).charge g : Module.End ℂ (k → ℂ)) w = Matrix.mulVec (Q g) w :=
  rfl

namespace S3Screening

open DihedralGroup

/-- The irreducible representations of `S₃ ≅ D₃`: the trivial one, the sign, and the
two-dimensional one. -/
inductive Irrep
  | triv
  | sgn
  | std
  deriving DecidableEq

/-- The basis of the space of an irreducible representation. -/
def Irrep.Dim : Irrep → Type
  | .triv => Fin 1
  | .sgn => Fin 1
  | .std => Fin 2

/-- The basis of an irreducible representation is finite. -/
instance (J : Irrep) : Fintype J.Dim := by
  cases J <;> exact inferInstanceAs (Fintype (Fin _))

/-- The basis of an irreducible representation has decidable equality. -/
instance (J : Irrep) : DecidableEq J.Dim := by
  cases J <;> exact inferInstanceAs (DecidableEq (Fin _))

/-- The first basis vector of every irreducible representation. -/
def Irrep.base : ∀ J : Irrep, J.Dim
  | .triv => (0 : Fin 1)
  | .sgn => (0 : Fin 1)
  | .std => (0 : Fin 2)

/-- The sign of `D₃`: `1` on the rotations, `-1` on the reflections. -/
def sgnZ : DihedralGroup 3 → ℤ
  | r _ => 1
  | sr _ => -1

/-- The sign representation. -/
def sgnRep : DihedralGroup 3 →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := (sgnZ g : ℂ) • 1
  map_one' := by
    change ((sgnZ (r 0) : ℤ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
    simp [sgnZ]
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> simp [sgnZ]

/-- **The irreducible representations of `D₃`**, the blocks of the representation basis. -/
def irrepRep : ∀ J : Irrep, DihedralGroup 3 →* Matrix J.Dim J.Dim ℂ
  | .triv => 1
  | .sgn => sgnRep
  | .std => D3.rep

/-- The first diagonal entry of an irreducible representation. -/
def entry : Irrep → DihedralGroup 3 → ℂ
  | .triv, _ => 1
  | .sgn, g => sgnZ g
  | .std, g => D3.rep g 0 0

/-- The entry of the trivial representation is `1`. -/
@[simp]
theorem entry_triv (g : DihedralGroup 3) : entry .triv g = 1 :=
  rfl

/-- The entry of the two-dimensional representation is its entry `(0, 0)`. -/
theorem entry_std (g : DihedralGroup 3) : entry .std g = D3.rep g 0 0 :=
  rfl

/-- The diagonal entry of an irreducible representation at its first basis vector. -/
theorem irrepRep_base (J : Irrep) (g : DihedralGroup 3) :
    irrepRep J g J.base J.base = entry J g := by
  cases J
  · exact Matrix.one_apply_eq (0 : Fin 1)
  · change ((sgnZ g : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = _
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  · rfl

/-- The sum over `D₃` of a matter factor and of the factors of `o` links leaving and `i` links
entering a vertex, with integer entries. -/
def vertexSum (b : Bool) (a : Fin 2) (o i : ℕ) : ℤ :=
  ∑ h : DihedralGroup 3, (if b then D3.repZ h a a else 1) * D3.repZ h⁻¹ 0 0 ^ o *
    D3.repZ h 0 0 ^ i

/-- **The vertex sums do not vanish** for a vertex with no link of the loops, or with two, and
at a charge with two links of the loops, for the matter index `1` if no link leaves the vertex
and `0` otherwise. -/
theorem vertexSum_ne_zero (b : Bool) {o i : ℕ} (h : o + i = 0 ∨ o + i = 2)
    (hb : b = true → o + i = 2) : vertexSum b (if o = 0 then 1 else 0) o i ≠ 0 := by
  have ho : o ≤ 2 := by omega
  have hi : i ≤ 2 := by omega
  interval_cases o <;> interval_cases i <;> cases b <;>
    first | decide | omega | simp at hb

/-- The entries of the two-dimensional representation are integers. -/
theorem rep_apply (h : DihedralGroup 3) (a b : Fin 2) : D3.rep h a b = (D3.repZ h a b : ℂ) :=
  rfl

/-! ### Loops of flux through the charges on any lattice -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  (T : Finset E) (x y : V) {n : Type*} [Fintype n] [DecidableEq n]
  (Dj : DihedralGroup 3 →* Matrix n n ℂ)

/-- The configuration of representations: the two-dimensional one on the links of `T`, the
trivial one elsewhere. -/
def blocks (e : E) : Irrep :=
  if e ∈ T then .std else .triv

/-- The charges: the two-dimensional representation at `x` and `y`, the trivial one elsewhere. -/
def chargeRep (v : V) : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℂ :=
  if v = x ∨ v = y then D3.rep else 1

/-- **Static charges in the two-dimensional representation at `x` and `y`**, and neutral matter
`ℂ²` at the other vertices. -/
abbrev matter (v : V) : Matter Dj (Module.End ℂ (Fin 2 → ℂ)) :=
  Matter.static Dj (chargeRep x y v)

/-- The number of links of `T` leaving a vertex. -/
def outDeg (v : V) : ℕ :=
  (T.filter (Λ.src · = v)).card

/-- The number of links of `T` entering a vertex. -/
def inDeg (v : V) : ℕ :=
  (T.filter (Λ.dst · = v)).card

/-- The basis vector of the matter at a vertex in the product state: `e₁` if no link of `T` leaves
the vertex, `e₀` otherwise. -/
def matterIndex (v : V) : Fin 2 :=
  if outDeg Λ T v = 0 then 1 else 0

/-- The product state: the basis vector `matterIndex` of the matter at every vertex, the matrix
unit `E₀₀` of the two-dimensional representation on the links of `T` and the state without flux
elsewhere. -/
def screenedProduct : (⨂[ℂ] _ : V, Fin 2 → ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space Irrep.Dim) :=
  PiTensorProduct.tprod ℂ (fun v ↦ Pi.single (matterIndex Λ T v) 1) ⊗ₜ[ℂ]
    PiTensorProduct.tprod ℂ fun e ↦
      DFinsupp.single (blocks T e) (Matrix.single (blocks T e).base (blocks T e).base 1)

/-- **The screened state**: the gauge average of the product state, loops of flux in the
two-dimensional representation along `T` binding the charges. -/
def screenedState (C : RepBasis.Coupling irrepRep Dj) :
    (⨂[ℂ] _ : V, Fin 2 → ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space Irrep.Dim) :=
  RepBasis.gaugeAverage Λ C (matter x y Dj) (screenedProduct Λ T)

omit [Fintype V] [Fintype E] in
/-- The product state lies in the configuration `blocks T`. -/
theorem configProj_screenedProduct :
    RepBasis.configProj Irrep.Dim (fun _ : V ↦ Fin 2 → ℂ) (blocks T) (screenedProduct Λ T) =
      screenedProduct Λ T := by
  rw [screenedProduct, RepBasis.configProj_tprod]
  simp [RepBasis.blockProj_single]

omit [Fintype V] in
/-- The entries of the links leaving a vertex: one factor `D(h)₀₀` for every link of `T`. -/
theorem prod_src_entry (h : DihedralGroup 3) (v : V) :
    ∏ e with Λ.src e = v, entry (blocks T e) h = D3.rep h 0 0 ^ outDeg Λ T v := by
  simp only [blocks, apply_ite (fun J ↦ entry J h), entry_triv]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_filter,
    outDeg, entry_std]
  congr 2
  ext e
  simp [and_comm]

omit [Fintype V] in
/-- The entries of the links entering a vertex: one factor `D(h)₀₀` for every link of `T`. -/
theorem prod_dst_entry (h : DihedralGroup 3) (v : V) :
    ∏ e with Λ.dst e = v, entry (blocks T e) h = D3.rep h 0 0 ^ inDeg Λ T v := by
  simp only [blocks, apply_ite (fun J ↦ entry J h), entry_triv]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_filter,
    inDeg, entry_std]
  congr 2
  ext e
  simp [and_comm]

omit [Fintype V] in
/-- The vertex factor of the screened state as an integer vertex sum. -/
theorem vertex_factor_eq (v : V) :
    ∑ h : DihedralGroup 3, (LinearMap.proj (matterIndex Λ T v) : Module.Dual ℂ (Fin 2 → ℂ))
        (((matter x y Dj v).charge h : Module.End ℂ (Fin 2 → ℂ))
          (Pi.single (matterIndex Λ T v) 1)) *
        (∏ e with Λ.src e = v, irrepRep (blocks T e) h⁻¹ (blocks T e).base (blocks T e).base) *
        ∏ e with Λ.dst e = v, irrepRep (blocks T e) h (blocks T e).base (blocks T e).base =
      (vertexSum (decide (v = x ∨ v = y)) (matterIndex Λ T v) (outDeg Λ T v) (inDeg Λ T v) :
        ℂ) := by
  simp only [irrepRep_base, prod_src_entry, prod_dst_entry, Matter.static_charge_apply,
    LinearMap.proj_apply, Matrix.mulVec_single_one, vertexSum, chargeRep]
  by_cases hv : v = x ∨ v = y <;> simp [hv, rep_apply]

/-- **The screened state is nonzero** when every vertex lies on zero or two links of `T`, and the
charges on two: `T` is a union of disjoint loops, one through each charge. -/
theorem screenedState_ne_zero
    (hdeg : ∀ v, outDeg Λ T v + inDeg Λ T v = 0 ∨ outDeg Λ T v + inDeg Λ T v = 2)
    (hx : outDeg Λ T x + inDeg Λ T x = 2) (hy : outDeg Λ T y + inDeg Λ T y = 2)
    (C : RepBasis.Coupling irrepRep Dj) : screenedState Λ T x y Dj C ≠ 0 := by
  intro h0
  have h := congrArg (tensorFunctional
    (fun v ↦ (LinearMap.proj (matterIndex Λ T v) : Module.Dual ℂ (Fin 2 → ℂ)))
    (fun e ↦ RepBasis.entryFunctional Irrep.Dim (blocks T e) (blocks T e).base)) h0
  rw [map_zero, screenedState, screenedProduct, RepBasis.tensorFunctional_gaugeAverage] at h
  refine (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_) h
  rw [vertex_factor_eq]
  refine Int.cast_ne_zero.mpr (vertexSum_ne_zero _ (hdeg v) fun hb ↦ ?_)
  rcases of_decide_eq_true hb with rfl | rfl
  exacts [hx, hy]

/-- The screened state is gauge invariant. -/
theorem gauge_screenedState (C : RepBasis.Coupling irrepRep Dj) (g : V → DihedralGroup 3) :
    ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) (matter x y Dj)).gauge g :
      Module.End ℂ ((⨂[ℂ] _ : V, Fin 2 → ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space Irrep.Dim)))
        (screenedState Λ T x y Dj C) = screenedState Λ T x y Dj C :=
  RepBasis.gauge_gaugeAverage Λ C _ g _

/-- **The screened state is an eigenvector of the electric term** `H_E = Σ_e f(J_e)` with the
energy `Σ_e f(r e)` of its configuration. -/
theorem hasEigenvector_screenedState
    (hdeg : ∀ v, outDeg Λ T v + inDeg Λ T v = 0 ∨ outDeg Λ T v + inDeg Λ T v = 2)
    (hx : outDeg Λ T x + inDeg Λ T x = 2) (hy : outDeg Λ T y + inDeg Λ T y = 2)
    (C : RepBasis.Coupling irrepRep Dj) (f : Irrep → ℝ) :
    Module.End.HasEigenvector ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink)
      (matter x y Dj)).electric (fun _ ↦ RepBasis.electric fun J ↦ (f J : ℂ)))
      (∑ e, (f (blocks T e) : ℂ)) (screenedState Λ T x y Dj C) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (RepBasis.electric_gaugeAverage Λ C _ _ _
    (configProj_screenedProduct Λ T)), screenedState_ne_zero Λ T x y Dj hdeg hx hy C⟩

omit [Fintype V] [DecidableEq V] in
/-- With no energy on the trivial representation, the energy of the configuration is
`|T| f(r)`. -/
theorem sum_blocks {f : Irrep → ℝ} (hf : f .triv = 0) :
    ∑ e, (f (blocks T e) : ℂ) = T.card * f .std := by
  classical
  simp only [blocks, apply_ite (fun J ↦ (f J : ℂ)), hf, Complex.ofReal_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### The square lattice on a rectangle -/

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The number of links of `T` at a vertex as a sum of indicators. -/
theorem outDeg_add_inDeg (v : V) :
    outDeg Λ T v + inDeg Λ T v =
      ∑ e ∈ T, ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then 1 else 0) := by
  rw [outDeg, inDeg, Finset.card_filter, Finset.card_filter, Finset.sum_add_distrib]

/-- Every corner of a plaquette lies on two of its links, every other vertex on none. -/
theorem plaquette_deg {m n : ℕ} (p : Fin m × Fin n) (v : Fin (m + 1) × Fin (n + 1)) :
    outDeg (squareRectangle m n) (rectanglePlaquette p).links v +
        inDeg (squareRectangle m n) (rectanglePlaquette p).links v =
      if (v.1 = p.1.castSucc ∨ v.1 = p.1.succ) ∧ (v.2 = p.2.castSucc ∨ v.2 = p.2.succ) then 2
      else 0 := by
  obtain ⟨a, b⟩ := v
  obtain ⟨i, j⟩ := p
  rw [outDeg_add_inDeg]
  simp only [rectanglePlaquette, Lattice.Path.links, insert_empty_eq]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

variable (k l : ℕ)

/-- The plaquette at the left end of the rectangle of `(k + 4) × (l + 2)` vertices. -/
def leftPlaquette : Fin (k + 3) × Fin (l + 1) :=
  (0, 0)

/-- The plaquette at the right end of the rectangle. -/
def rightPlaquette : Fin (k + 3) × Fin (l + 1) :=
  (Fin.last (k + 2), 0)

/-- The charge at the lower left corner of the rectangle. -/
def leftCharge : Fin (k + 4) × Fin (l + 2) :=
  (0, 0)

/-- The charge at the lower right corner of the rectangle, at distance `k + 3` from the left
one. -/
def rightCharge : Fin (k + 4) × Fin (l + 2) :=
  (Fin.last (k + 3), 0)

/-- The links of the two end plaquettes, carrying the two loops of flux. -/
def loops : Finset ((Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1))) :=
  (rectanglePlaquette (leftPlaquette k l)).links ∪ (rectanglePlaquette (rightPlaquette k l)).links

/-- The two end plaquettes share no link. -/
theorem disjoint_plaquettes : Disjoint (rectanglePlaquette (leftPlaquette k l)).links
    (rectanglePlaquette (rightPlaquette k l)).links := by
  simp only [rectanglePlaquette, Lattice.Path.links, insert_empty_eq, leftPlaquette,
    rightPlaquette, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
    Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_singleton]
  simp [Fin.ext_iff]

/-- The two loops have eight links. -/
theorem card_loops : (loops k l).card = 8 := by
  rw [loops, Finset.card_union_of_disjoint (disjoint_plaquettes k l),
    card_links_rectanglePlaquette, card_links_rectanglePlaquette]
  rfl

/-- The number of links of the loops at a vertex: two at each corner of an end plaquette. -/
theorem deg_loops (v : Fin (k + 4) × Fin (l + 2)) :
    outDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v +
        inDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v =
      (if ((v.1 : ℕ) = 0 ∨ (v.1 : ℕ) = 1) ∧ ((v.2 : ℕ) = 0 ∨ (v.2 : ℕ) = 1) then 2 else 0) +
        if ((v.1 : ℕ) = k + 2 ∨ (v.1 : ℕ) = k + 3) ∧ ((v.2 : ℕ) = 0 ∨ (v.2 : ℕ) = 1) then 2
        else 0 := by
  rw [outDeg_add_inDeg, loops, Finset.sum_union (disjoint_plaquettes k l), ← outDeg_add_inDeg,
    ← outDeg_add_inDeg, plaquette_deg, plaquette_deg]
  simp only [leftPlaquette, rightPlaquette, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, Fin.val_last, zero_add]

/-- Every vertex lies on zero or two links of the loops. -/
theorem deg_loops_mem (v : Fin (k + 4) × Fin (l + 2)) :
    outDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v +
        inDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v = 0 ∨
      outDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v +
        inDeg (squareRectangle (k + 3) (l + 1)) (loops k l) v = 2 := by
  rw [deg_loops]
  split_ifs <;> omega

/-- The left charge lies on two links of the loops. -/
theorem deg_leftCharge :
    outDeg (squareRectangle (k + 3) (l + 1)) (loops k l) (leftCharge k l) +
        inDeg (squareRectangle (k + 3) (l + 1)) (loops k l) (leftCharge k l) = 2 := by
  rw [deg_loops]
  simp [leftCharge]

/-- The right charge lies on two links of the loops. -/
theorem deg_rightCharge :
    outDeg (squareRectangle (k + 3) (l + 1)) (loops k l) (rightCharge k l) +
        inDeg (squareRectangle (k + 3) (l + 1)) (loops k l) (rightCharge k l) = 2 := by
  rw [deg_loops]
  simp [rightCharge]

/-- The horizontal coordinate, a potential of slope at most one. -/
def coordinate (v : Fin (k + 4) × Fin (l + 2)) : ℤ :=
  v.1

/-- The horizontal coordinate changes by at most one along a link. -/
theorem abs_coordinate_sub_le (e : (Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1))) :
    |coordinate k l ((squareRectangle (k + 3) (l + 1)).src e) -
      coordinate k l ((squareRectangle (k + 3) (l + 1)).dst e)| ≤ 1 := by
  rcases e with ⟨i, b⟩ | ⟨a, j⟩ <;> simp [coordinate]

/-- The charges are `k + 3` apart in the horizontal coordinate. -/
theorem coordinate_rightCharge_sub :
    coordinate k l (rightCharge k l) - coordinate k l (leftCharge k l) = k + 3 := by
  simp [coordinate, rightCharge, leftCharge]

/-- **Two charges in the two-dimensional representation of `S₃` at distance `k + 3` are screened
at the energy `8 f(r)`**: on the square lattice on the rectangle of `(k + 4) × (l + 2)` vertices,
with charges at the two lower corners, the loops of flux around the two end plaquettes give a
nonzero gauge-invariant eigenvector of `H_E = Σ_e f(J_e)` with the eigenvalue `8 f(r)`, whatever
the distance. -/
theorem screenedState_rectangle (C : RepBasis.Coupling irrepRep Dj) {f : Irrep → ℝ}
    (hf : f .triv = 0) :
    (∀ g, ((GaugeSystem.tensor (squareRectangle (k + 3) (l + 1)) (fun _ ↦ C.gaugeLink)
        (matter (leftCharge k l) (rightCharge k l) Dj)).gauge g :
        Module.End ℂ ((⨂[ℂ] _ : Fin (k + 4) × Fin (l + 2), Fin 2 → ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1)),
            RepBasis.Space Irrep.Dim)))
        (screenedState (squareRectangle (k + 3) (l + 1)) (loops k l) (leftCharge k l)
          (rightCharge k l) Dj C) =
        screenedState (squareRectangle (k + 3) (l + 1)) (loops k l) (leftCharge k l)
          (rightCharge k l) Dj C) ∧
      Module.End.HasEigenvector ((GaugeSystem.tensor (squareRectangle (k + 3) (l + 1))
        (fun _ ↦ C.gaugeLink) (matter (leftCharge k l) (rightCharge k l) Dj)).electric
          (fun _ ↦ RepBasis.electric fun J ↦ (f J : ℂ))) ((8 * f .std : ℝ) : ℂ)
        (screenedState (squareRectangle (k + 3) (l + 1)) (loops k l) (leftCharge k l)
          (rightCharge k l) Dj C) := by
  refine ⟨gauge_screenedState _ _ _ _ Dj C, ?_⟩
  have h := hasEigenvector_screenedState _ _ _ _ Dj (deg_loops_mem k l) (deg_leftCharge k l)
    (deg_rightCharge k l) C f
  have hsum : ∑ e, (f (blocks (loops k l) e) : ℂ) = ((8 * f .std : ℝ) : ℂ) := by
    rw [sum_blocks _ hf, card_loops]
    push_cast
    rfl
  rw [hsum] at h
  exact h

/-- **The flux-tube bound fails for `S₃`**: for no `c > 0` is every eigenvalue of `H_E` on a
gauge-invariant state with charges in the two-dimensional representation at the two lower
corners of the rectangle at least `c` times the difference `φ(y) - φ(x) = k + 3` of the
horizontal coordinate, a potential of slope at most one. This is the conclusion of
`LGT.RepBasis.exists_eigenvalue_eq_and_le` for these charges and this potential; the hypothesis
of that theorem that fails is the central element acting nontrivially on the charge
(`LGT.S3Screening.eq_one_of_matterEmb_charge`). -/
theorem not_forall_le_eigenvalue (C : RepBasis.Coupling irrepRep Dj) {f : Irrep → ℝ}
    (hf : f .triv = 0) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ k : ℕ, ∀ Ψ, (∀ g, ((GaugeSystem.tensor (squareRectangle (k + 3) (l + 1))
        (fun _ ↦ C.gaugeLink) (matter (leftCharge k l) (rightCharge k l) Dj)).gauge g :
        Module.End ℂ ((⨂[ℂ] _ : Fin (k + 4) × Fin (l + 2), Fin 2 → ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin (k + 3) × Fin (l + 2)) ⊕ (Fin (k + 4) × Fin (l + 1)),
            RepBasis.Space Irrep.Dim))) Ψ = Ψ) →
      ∀ a, Module.End.HasEigenvector ((GaugeSystem.tensor (squareRectangle (k + 3) (l + 1))
        (fun _ ↦ C.gaugeLink) (matter (leftCharge k l) (rightCharge k l) Dj)).electric
          (fun _ ↦ RepBasis.electric fun J ↦ (f J : ℂ))) a Ψ →
        ∃ t : ℝ, a = t ∧
          c * ((coordinate k l (rightCharge k l) - coordinate k l (leftCharge k l) : ℤ) : ℝ) ≤
            t := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * f .std / c)
  obtain ⟨hinv, heig⟩ := screenedState_rectangle Dj k l C hf
  obtain ⟨t, ht, hle⟩ := h k _ hinv _ heig
  rw [Complex.ofReal_inj] at ht
  rw [coordinate_rightCharge_sub, ← ht] at hle
  rw [div_lt_iff₀ hc] at hk
  push_cast at hle
  nlinarith

/-! ### No central element acts nontrivially on the charge -/

/-- The centre of `D₃ ≅ S₃` is trivial. -/
theorem center_eq_bot : Subgroup.center (DihedralGroup 3) = ⊥ :=
  DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)

/-- **Only the identity acts on the two-dimensional representation as a scalar.** -/
theorem eq_one_of_rep_eq_smul_one {z : DihedralGroup 3} {c : ℂ} (h : D3.rep z = c • 1) :
    z = 1 := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [rep_apply, Matrix.smul_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq,
    smul_eq_mul, mul_one, mul_zero, Int.cast_eq_zero] at h01 h10 h00 h11
  have key : ∀ z : DihedralGroup 3, D3.repZ z 0 1 = 0 → D3.repZ z 1 0 = 0 →
      D3.repZ z 0 0 = D3.repZ z 1 1 → z = 1 := by decide
  exact key z h01 h10 (by exact_mod_cast h00.trans h11.symm)

omit [Fintype V] [Fintype E] in
/-- **The hypothesis of the flux-tube bound cannot be met.** If `z` acts as a scalar on every
block of the representation basis, as `LGT.RepBasis.exists_eigenvalue_eq_and_le` requires, then
`z = 1`, so it acts trivially on the charge at `x`: on a nonzero state its eigenvalue `ω` is
`1`. -/
theorem eq_one_of_matterEmb_charge (C : RepBasis.Coupling irrepRep Dj) {z : DihedralGroup 3}
    {χ : Irrep → ℂ} (hz : ∀ J, irrepRep J z = χ J • 1) {ω : ℂ}
    {Ψ : (⨂[ℂ] _ : V, Fin 2 → ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space Irrep.Dim)} (hΨ : Ψ ≠ 0)
    (hx : (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) (matter x y Dj)).matterEmb x
      ((matter x y Dj x).charge z) Ψ = ω • Ψ) : ω = 1 := by
  obtain rfl := eq_one_of_rep_eq_smul_one (hz .std)
  rw [map_one, Units.val_one, map_one, Module.End.one_apply] at hx
  have h : (ω - 1) • Ψ = 0 := by rw [sub_smul, one_smul, ← hx, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hΨ)

end S3Screening

end LGT
