/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.RepBasisLattice.FluxTubeMinimal
import LGTLean.Realization.RepresentationBasisSpinNetwork

/-!
# The strong-coupling vacuum and its excitations for a general gauge group

In the strong-coupling limit the Kogut–Susskind Hamiltonian reduces to its electric part
`H_E = Σ_e f(J_e)`, a function of the irreducible representation on every link; for a compact Lie
group `f(J) = (g²/2) C₂(J)`. This file proves the strong-coupling statements of arXiv:1503.02312v2,
lines 1093–1157, for any gauge group with links in the representation basis `⊕_J V_J ⊗ V_J^*`
(`LGT.RepBasis.Coupling`), any matter and any finite lattice. Let `J₀` be the trivial
representation and `|0⟩` the matrix `1` in its block.

* **The vacuum carries no electric field** (lines 1093–1104): `f(J) |0⟩ = 0` on a link, and if
  `f(J₀) = 0` and `f(J) > 0` for `J ≠ J₀`, the states annihilated by `H_E` are exactly the states
  `a ⊗ |0⟩^{⊗E}` with `a` a state of the matter; without matter the vacuum is unique up to a
  scalar.
* **Exciting a link** (lines 1106–1127): the link variable of the representation `r` sends `|0⟩`
  into the block `r`, so `f(J) U_{mm'} |0⟩ = f(r) U_{mm'} |0⟩`. That no other block occurs is
  Schur's lemma: the component of `U` from `J₀` to `K` is an intertwiner from `K` to `r`
  (`LGT.RepBasis.Coupling.φ_eq_zero_of_forall_eq_zero`).
* **Flux lines** (lines 1127–1157): on a path that follows no link twice, every entry
  `W(p)_{ij} |Ω⟩` of the Wilson line has the energy `f(r) |p|`, and so does the Wilson loop of a
  closed path, which is gauge invariant.

That the direct line minimizes the energy between two charges is false for a general
representation and proved when a central element acts nontrivially on the charge
(`LGTLean/Models/RepBasisLattice/FluxTubeMinimal.lean`).

The source works on the infinite lattice, where the vacuum is a product state over all links;
the statements here are for finite lattices, and those for infinite lattices are in
`LGTLean/Models/RepBasisLattice/InfiniteLattice.lean`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1075–1157.

## Main definitions

* `LGT.RepBasis.linkVacuum`, `LGT.RepBasis.vacuum` — no flux on a link and on the lattice;
  `LGT.RepBasis.pureVacuum` for the pure gauge theory.

## Main results

* `LGT.RepBasis.electric_eq_zero_iff`, `LGT.RepBasis.electric_pureSystem_eq_zero_iff` — the states
  without electric energy.
* `LGT.RepBasis.electric_U_linkVacuum` — the energy of an excited link.
* `LGT.RepBasis.electric_wilsonLine_vacuum`, `LGT.RepBasis.electric_wilsonLoop_vacuum` — the
  energy of a flux line.
* `LGT.RepBasis.gauge_vacuum`, `LGT.RepBasis.gauge_wilsonLoop_vacuum` — gauge invariance.
-/

open scoped Matrix TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace RepBasis

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι] {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {n : Type*} [Fintype n] [DecidableEq n]
  {Dj : G →* Matrix n n ℂ} (C : Coupling D Dj)

/-! ### One link -/

/-- The link without flux `|0⟩`: the matrix `1` in the block of the trivial representation `J₀`.
Source: arXiv:1503.02312v2, lines 1095–1104. -/
def linkVacuum (J₀ : ι) : Space d :=
  DFinsupp.single J₀ 1

variable {J₀ : ι} {f : ι → ℂ}

omit [∀ J, Fintype (d J)] in
/-- **`L² |0⟩ = 0`**: the link without flux has no electric energy. Source: arXiv:1503.02312v2,
line 1102. -/
theorem electric_linkVacuum (hf : f J₀ = 0) : electric f (linkVacuum (d := d) J₀) = 0 := by
  rw [linkVacuum, electric_single, hf, zero_smul, DFinsupp.single_zero]

omit [∀ J, Fintype (d J)] in
theorem blockProj_linkVacuum : blockProj d J₀ (linkVacuum J₀) = linkVacuum J₀ := by
  simp [linkVacuum, blockProj_single]

omit [∀ J, Fintype (d J)] in
/-- The trivial block is one-dimensional: its states are the multiples of `|0⟩`. -/
theorem exists_blockProj_eq_smul [Unique (d J₀)] (Ψ : Space d) :
    ∃ c : ℂ, blockProj d J₀ Ψ = c • linkVacuum J₀ := by
  refine ⟨Ψ J₀ default default, DFinsupp.ext fun K ↦ ?_⟩
  rw [blockProj_apply, linkVacuum, DFinsupp.smul_apply]
  by_cases h : K = J₀
  · subst h
    ext a b
    obtain rfl := Subsingleton.elim a default
    obtain rfl := Subsingleton.elim b default
    simp
  · simp [h, Ne.symm h]

namespace Coupling

omit [DecidableEq ι] in
/-- **Schur's lemma for the link variable on the trivial block**: a block `K` with no nonzero
intertwiner to the representation `Dj` of the link variable is not reached from the trivial
representation. For irreducible blocks this is every `K` not equivalent to `Dj`. -/
theorem φ_eq_zero_of_forall_eq_zero (h₀ : ∀ g, D J₀ g = 1) {K : ι}
    (hK : ∀ T : Matrix n (d K) ℂ, (∀ g, T * D K g = Dj g * T) → T = 0) (m : n) :
    C.φ m J₀ K = 0 := by
  ext k a
  refine congrFun₂ (hK (Matrix.of fun m k ↦ C.φ m J₀ K k a) fun g ↦ ?_) m k
  ext m k
  have h := C.φ_eq g⁻¹ J₀ K m
  rw [h₀, Matrix.transpose_one, Matrix.mul_one, inv_inv] at h
  have h := congrFun₂ h k a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, ← h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [DecidableEq ι] in
/-- The reverse link variable reaches from the trivial block only the blocks with a nonzero
intertwiner to the contragredient of `Dj`. -/
theorem φ'_eq_zero_of_forall_eq_zero (h₀ : ∀ g, D J₀ g = 1) {K : ι}
    (hK : ∀ T : Matrix n (d K) ℂ, (∀ g, T * D K g = (Dj g⁻¹)ᵀ * T) → T = 0) (m : n) :
    C.φ' m J₀ K = 0 := by
  ext k a
  refine congrFun₂ (hK (Matrix.of fun m k ↦ C.φ' m J₀ K k a) fun g ↦ ?_) m k
  ext m k
  have h := C.φ'_eq g⁻¹ J₀ K m
  rw [h₀, Matrix.transpose_one, Matrix.mul_one, inv_inv] at h
  have h := congrFun₂ h k a
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ← h]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Coupling

variable {K₀ : ι}

/-- **`L² U_{mm'} |0⟩ = C₂(r) U_{mm'} |0⟩`**: exciting a link by the link variable of the
representation `r`, the block `K₀`, costs the electric energy of `r`. Source: arXiv:1503.02312v2,
lines 1106–1127. -/
theorem electric_U_linkVacuum (hU : ∀ K ∈ C.nbr J₀, K ≠ K₀ → ∀ m, C.φ m J₀ K = 0) (a b : n) :
    electric f (C.U a b (linkVacuum J₀)) = f K₀ • C.U a b (linkVacuum J₀) := by
  have h := LinearMap.congr_fun (electric_mul_blockOp_mul_blockProj f C.nbr (C.φ a) (C.ψ b)
    fun K hK hne ↦ hU K hK hne a) (linkVacuum J₀)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, blockProj_linkVacuum] at h
  exact h

/-! ### The lattice -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter Dj (Module.End ℂ (MM v)))

variable (d E) in
/-- **The strong-coupling state without flux**: `|0⟩` on every link and the product state `φ` of
the matter. Source: arXiv:1503.02312v2, lines 1095–1104. -/
def vacuum (J₀ : ι) (φ : ∀ v, MM v) : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d) :=
  PiTensorProduct.tprod ℂ φ ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀

/-- The state without flux is fixed by the projections onto no flux of any set of links. -/
theorem fluxFree_vacuum (φ : ∀ v, MM v) (s : Finset E) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).fluxFree (fun _ ↦ blockProj d J₀) s
      (vacuum d E J₀ φ) = vacuum d E J₀ φ := by
  unfold GaugeSystem.fluxFree vacuum
  erw [GaugeSystem.tensor_noncommProd_linkEmb_tprod]
  congr 2
  funext e
  split_ifs
  · exact blockProj_linkVacuum
  · rfl

variable [Fintype E]

/-- **The state without flux has no electric energy**: `H_E |Ω_φ⟩ = 0`. -/
theorem electric_vacuum (hf : f J₀ = 0) (φ : ∀ v, MM v) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ electric f)
      (vacuum d E J₀ φ) = 0 := by
  have he : ∀ e, (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).linkEmb e
      (electric f) (vacuum d E J₀ φ) = (0 : ℂ) • vacuum d E J₀ φ := fun e ↦
    GaugeSystem.tensor_linkEmb_tprod_of_eq_smul _ _ _ e _ _ _
      (by rw [electric_linkVacuum hf, zero_smul])
  simp only [GaugeSystem.electric, LinearMap.sum_apply, he, zero_smul, Finset.sum_const_zero]

omit [DecidableEq V] [DecidableEq E] [∀ J, Fintype (d J)] [Fintype E] in
/-- The states without flux on any link are the products of a matter state and `|0⟩^{⊗E}`. -/
theorem exists_configProj_eq_tmul [Finite E] [Unique (d J₀)]
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)) :
    ∃ a : ⨂[ℂ] v, MM v, configProj d MM (fun _ ↦ J₀) Ψ =
      a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀ := by
  have := Fintype.ofFinite E
  induction Ψ using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using PiTensorProduct.induction_on with
    | smul_tprod c l =>
      choose k hk using fun e ↦ exists_blockProj_eq_smul (J₀ := J₀) (l e)
      refine ⟨(c * ∏ e, k e) • a, ?_⟩
      rw [configProj, LinearMap.lTensor_tmul, map_smul, PiTensorProduct.map_tprod]
      simp only [hk]
      rw [MultilinearMap.map_smul_univ, smul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      simp only [RingHom.id_apply]
    | add b b' hb hb' =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨y, hy⟩ := hb'
      exact ⟨x + y, by rw [TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.add_tmul]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, TensorProduct.add_tmul]⟩

/-- **The strong-coupling vacuum carries no electric field and is unique**: let the electric
energy vanish on the trivial representation `J₀` and be positive on every other one, as the
Casimir operator is. Then `H_E Ψ = 0` if and only if `Ψ = a ⊗ |0⟩^{⊗E}` with `a` a state of the
matter. Source: arXiv:1503.02312v2, lines 1093–1104. -/
theorem electric_eq_zero_iff [Unique (d J₀)] {f : ι → ℝ} (hf : f J₀ = 0)
    (hpos : ∀ J, J ≠ J₀ → 0 < f J) {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)} :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric
        (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ = 0 ↔
      ∃ a : ⨂[ℂ] v, MM v, Ψ = a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀ := by
  have hf0 : ∀ J, 0 ≤ f J := fun J ↦ by
    by_cases h : J = J₀
    · rw [h, hf]
    · exact (hpos J h).le
  constructor
  · intro h
    have hr : ∀ r : E → ι, r ≠ (fun _ ↦ J₀) → configProj d MM r Ψ = 0 := fun r hr ↦ by
      obtain ⟨hH, hc⟩ := electric_mul_configProj Λ C matter (fun J ↦ (f J : ℂ)) r
      have h1 := LinearMap.congr_fun (hc.eq.symm.trans hH) Ψ
      rw [mul_apply_eq_comp, h, map_zero, LinearMap.smul_apply] at h1
      refine (smul_eq_zero.1 h1.symm).resolve_left ?_
      obtain ⟨e, he⟩ := Function.ne_iff.1 hr
      have : 0 < ∑ e, f (r e) :=
        Finset.sum_pos' (fun e _ ↦ hf0 _) ⟨e, Finset.mem_univ e, hpos _ he⟩
      exact_mod_cast this.ne'
    obtain ⟨F, hF⟩ := exists_projTensor_eq Ψ
    obtain ⟨a, ha⟩ := exists_configProj_eq_tmul (J₀ := J₀) Ψ
    have hΨ := LinearMap.congr_fun (sum_configProj (d := d) (E := E) (MM := MM) (insert J₀ F)) Ψ
    rw [LinearMap.sum_apply, Finset.sum_eq_single (fun _ ↦ J₀) (fun r _ h ↦ hr r h)
        fun h ↦ (h (Fintype.mem_piFinset.2 fun _ ↦ Finset.mem_insert_self _ _)).elim,
      projTensor_apply_of_subset (Finset.subset_insert J₀ F) hF] at hΨ
    exact ⟨a, hΨ.symm.trans ha⟩
  · rintro ⟨a, rfl⟩
    have h := LinearMap.congr_fun
      (electric_mul_configProj Λ C matter (fun J ↦ (f J : ℂ)) fun _ ↦ J₀).1
      (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀)
    have hP : configProj d MM (fun _ ↦ J₀)
        (a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀) =
        a ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum J₀ := by
      rw [configProj, LinearMap.lTensor_tmul, PiTensorProduct.map_tprod]
      simp only [blockProj_linkVacuum]
    rw [mul_apply_eq_comp, LinearMap.smul_apply, hP] at h
    rw [h]
    simp [hf]

variable {K₁ : ι}

/-- **The energy of a flux line.** Let the link variable send the trivial block into the block
`K₀` and its reverse into the block `K₁` (the representation `r` and its conjugate), of the same
electric energy. For a path `p` that follows no link twice, in either direction, every entry
`W(p)_{ij} |Ω_φ⟩` is an eigenvector of `H_E` with eigenvalue `f(r) |p|`. Source:
arXiv:1503.02312v2, lines 1127–1157, `H_E |R_{0,mm'}⟩ = (g²/2) C₂(r) R |R_{0,mm'}⟩`. -/
theorem electric_wilsonLine_vacuum (hf : f J₀ = 0)
    (hU : ∀ K ∈ C.nbr J₀, K ≠ K₀ → ∀ m, C.φ m J₀ K = 0)
    (hU' : ∀ K ∈ C.nbr J₀, K ≠ K₁ → ∀ m, C.φ' m J₀ K = 0) (hK : f K₁ = f K₀)
    {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) (i j : n) (φ : ∀ v, MM v) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ electric f)
        ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLine p i j
          (vacuum d E J₀ φ)) =
      (f K₀ * p.length) • (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLine p i j
        (vacuum d E J₀ φ) := by
  have h := GaugeSystem.electric_wilsonLine_of_card
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter) (fun _ ↦ electric f)
    (fun _ ↦ blockProj d J₀) (f K₀)
    (fun _ a b ↦ electric_mul_blockOp_mul_blockProj f _ _ _ fun K hK hne ↦ hU K hK hne a)
    (fun _ a b ↦ hK ▸ electric_mul_blockOp_mul_blockProj f _ _ _ fun K hK hne ↦ hU' K hK hne b)
    (fun _ ↦ electric_mul_blockProj hf) p hp i j (vacuum d E J₀ φ) 0
    (by rw [electric_vacuum C Λ matter hf, zero_smul]) (fluxFree_vacuum C Λ matter φ _)
  rwa [zero_add] at h

/-- **The energy of a Wilson loop** on a closed path that follows no link twice: `f(r) |p|`.
Source: arXiv:1503.02312v2, lines 1127–1131, `N` excited links have the energy
`N (g²/2) C₂(r)`. -/
theorem electric_wilsonLoop_vacuum (hf : f J₀ = 0)
    (hU : ∀ K ∈ C.nbr J₀, K ≠ K₀ → ∀ m, C.φ m J₀ K = 0)
    (hU' : ∀ K ∈ C.nbr J₀, K ≠ K₁ → ∀ m, C.φ' m J₀ K = 0) (hK : f K₁ = f K₀)
    {x : V} (p : Λ.Path x x) (hp : p.links.card = p.length) (φ : ∀ v, MM v) :
    (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).electric (fun _ ↦ electric f)
        ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p (vacuum d E J₀ φ)) =
      (f K₀ * p.length) • (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p
        (vacuum d E J₀ φ) := by
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    electric_wilsonLine_vacuum C Λ matter hf hU hU' hK p hp i i φ

variable [Fintype V]

/-- **The state without flux is gauge invariant** when the matter state of every vertex is. -/
theorem gauge_vacuum (h₀ : ∀ g, D J₀ g = 1) {φ : ∀ v, MM v}
    (hφ : ∀ v g, ((matter v).charge g : Module.End ℂ (MM v)) (φ v) = φ v) (g : V → G) :
    ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
      Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d))) (vacuum d E J₀ φ) =
      vacuum d E J₀ φ := by
  rw [vacuum, GaugeSystem.tensor_gauge_tprod]
  congr 2
  · funext v
    exact hφ v (g v)
  · funext e
    simp only [GaugeLink.leftRight_apply, Units.val_mul]
    change leftHom _ _ (rightHom _ _ (linkVacuum J₀)) = linkVacuum J₀
    rw [linkVacuum, rightHom_single, leftHom_single]
    simp [h₀]

/-- **The excited loop is gauge invariant**: the Wilson loop of a closed path applied to the
state without flux is gauge invariant when the matter state is. Source: arXiv:1503.02312v2,
lines 1131–1141. -/
theorem gauge_wilsonLoop_vacuum (h₀ : ∀ g, D J₀ g = 1) {φ : ∀ v, MM v}
    (hφ : ∀ v g, ((matter v).charge g : Module.End ℂ (MM v)) (φ v) = φ v) (g : V → G) {x : V}
    (p : Λ.Path x x) :
    ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).gauge g :
        Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)))
        ((GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p (vacuum d E J₀ φ)) =
      (GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter).wilsonLoop p (vacuum d E J₀ φ) := by
  set S := GaugeSystem.tensor Λ (fun _ ↦ C.gaugeLink) matter
  set u := S.gauge g
  have h := S.conj_gauge_wilsonLoop g p
  rw [conjAlgEquiv_apply] at h
  calc (u : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space d)))
        (S.wilsonLoop p (vacuum d E J₀ φ))
      = (↑u * S.wilsonLoop p * ↑u⁻¹ * ↑u) (vacuum d E J₀ φ) := by
        rw [Units.inv_mul_cancel_right, mul_apply_eq_comp]
    _ = S.wilsonLoop p (vacuum d E J₀ φ) := by
        rw [h, mul_apply_eq_comp, gauge_vacuum C Λ matter h₀ hφ g]

/-! ### The pure gauge theory -/

variable (d V E) in
omit [Fintype V] in
/-- **The strong-coupling vacuum of the pure gauge theory**: `LGT.RepBasis.vacuum` for the
one-dimensional matter of `LGT.RepBasis.pureSystem`. Source: arXiv:1503.02312v2,
lines 1095–1104. -/
abbrev pureVacuum (J₀ : ι) : PureSpace d V E :=
  vacuum d E J₀ fun _ : V ↦ Finsupp.single () 1

/-- **The vacuum of the pure gauge theory is gauge invariant.** -/
theorem pureVacuum_mem_physical (h₀ : ∀ g, D J₀ g = 1) :
    pureVacuum d V E J₀ ∈ (pureSystem C Λ).physical :=
  (GaugeSystem.mem_physical_iff (pureSystem C Λ) _).mpr
    (gauge_vacuum C Λ (fun _ ↦ Matter.trivial Dj (Module.End ℂ (Unit →₀ ℂ))) h₀ fun _ _ ↦ rfl)

omit [Fintype V] in
/-- **The vacuum of the pure gauge theory is the unique state without electric energy**, when the
trivial representation is one-dimensional and the energy `f` vanishes on it and is positive on
every other one. The statement holds on the whole state space, gauge invariant or not. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
theorem electric_pureSystem_eq_zero_iff [Finite V] [Unique (d J₀)] {f : ι → ℝ} (hf : f J₀ = 0)
    (hpos : ∀ J, J ≠ J₀ → 0 < f J) {Ψ : PureSpace d V E} :
    (pureSystem C Λ).electric (fun _ ↦ electric fun J ↦ (f J : ℂ)) Ψ = 0 ↔
      ∃ a : ℂ, Ψ = a • pureVacuum d V E J₀ := by
  have := Fintype.ofFinite V
  refine (electric_eq_zero_iff C Λ (fun _ ↦ Matter.trivial Dj _) hf hpos).trans ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(Basis.piTensorProduct fun _ : V ↦ Finsupp.basisSingleOne (R := ℂ)).repr a
      fun _ ↦ (), ?_⟩
    conv_lhs => rw [← (Basis.piTensorProduct fun _ : V ↦
      Finsupp.basisSingleOne (R := ℂ) (ι := Unit)).sum_repr a, Fintype.sum_unique]
    rw [← TensorProduct.smul_tmul', Basis.piTensorProduct_apply]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨a • PiTensorProduct.tprod ℂ fun _ ↦ Finsupp.single () 1,
      (TensorProduct.smul_tmul' _ _ _).symm⟩

end RepBasis

end LGT

end
