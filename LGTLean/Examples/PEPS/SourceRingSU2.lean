/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SourceTorusSU2
import LGTLean.Gauge.Lattices.RectangularTorusLoops
import LGTLean.States.PEPS.Fermionic.ProjectedExpectation
import LGTLean.States.PEPS.Fermionic.Relabel
import LGTLean.States.PEPS.Fermionic.RowTransferLimit

/-!
# The `SU(2)` state on the torus as a ring of layers, and its Wilson loops

The state with one matrix `T` at every vertex of a torus with even side lengths, in the chessboard
pattern of the two sublattices, is carried over to a ring of `N` equal blocks of `k` rows, `k` even.
The state on the torus with `N k` rows is, up to the names of the vertices and links, the state
joined from the states of the blocks, so that the results of
`LGTLean.States.PEPS.Fermionic.RowTransferLimit` apply to it.

* The expectation values of the rectangular Wilson loops of height `k (t + 1)`, in the state with
  the virtual modes projected out, are those computed by the transfer operators
  (`LGT.FermionicPEPS.SU2.rectangleValue_eq_rectangleExpect`). They do not depend on the corner of
  the rectangle (`LGT.FermionicPEPS.SU2.rectangleValue_add`).
* For a growing number of rows and fixed circumference `M` they converge, and the limits define a
  static potential `V ≥ 0` (`LGT.FermionicPEPS.SU2.exists_potential`).

**What is assumed.** The only hypotheses of the last theorem, besides even side lengths and the form
of `T`, are on the spectra of two finite matrices: a simple dominant eigenvalue of the averaged
operator of `k` rows, a semisimple dominant eigenvalue of the operator with the two vertical lines,
and a nonvanishing overlap of its eigenspace with the horizontal ends. The source finds these
spectra numerically. How `V` depends on the width of the rectangle is not proved.

The matrix `T` is any one that satisfies the Gauss law, `LGT.FermionicPEPS.SU2.IsLegForm`; the
matrix `T(t, x, z)` of the source is one case, and on a square torus the state is then
`LGT.PlaquetteExpansion.torusState` (`LGT.FermionicPEPS.SU2.torusState_eq_chessState`).

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 283–327 (the
state), 1255–1271 (long cylinders), 1389–1404 (Wilson lines) and 1516–1525 (Wilson loops).

## Main definitions

* `LGT.FermionicPEPS.SU2.chessState` — the state on a torus with even side lengths.
* `LGT.FermionicPEPS.SU2.rectangleValue` — the expectation value of a rectangular Wilson loop.

## Main results

* `LGT.FermionicPEPS.SU2.isRelabelling_unroll_legState`,
  `LGT.FermionicPEPS.SU2.isRelabelling_unroll_chessState` — the comparison.
* `LGT.FermionicPEPS.SU2.rectangleValue_add`,
  `LGT.FermionicPEPS.SU2.rectangleValue_eq_rectangleExpect`.
* `LGT.FermionicPEPS.SU2.tendsto_rectangleValue`, `LGT.FermionicPEPS.SU2.exists_potential`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2 Filter Topology

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

/-! ### The comparison on any graph -/

section Graph

variable {X E V' E' : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype V']
  [DecidableEq V'] [Fintype E'] [DecidableEq E'] {Γ : Lattice X E} {C : Set E}
  [DecidablePred (· ∈ C)] {N : ℕ} [NeZero N] {Λ' : Lattice V' E'}
  {φ : (Γ.cyclicCover C N).Iso Λ'} {dir : E → Bool} {dir' : E' → Bool} {even : X → Prop}
  [DecidablePred even] {even' : V' → Prop} [DecidablePred even']
  {hbip : ∀ e, even (Γ.dst e) ↔ ¬even (Γ.src e)}
  {hbip' : ∀ e, even' (Λ'.dst e) ↔ ¬even' (Λ'.src e)} {T : Matrix (Fin 5) (Fin 5) ℂ}

variable (φ) in
/-- The modes of the vertices of the layer `j` among all modes. -/
private def ringRow (j : ZMod N) :
    SiteMode X E (Fin 2) (Fin 2) ↪ SiteMode V' E' (Fin 2) (Fin 2) :=
  (rowModes (n := fun _ : X ↦ Fin 2) (r := fun _ : E ↦ Fin 2) (s := fun _ : E ↦ Fin 2) C j).trans
    (relabelModes (n := fun _ : V' ↦ Fin 2) (r := fun _ : E' ↦ Fin 2) (s := fun _ : E' ↦ Fin 2)
      φ.vertex φ.link).toEmbedding

variable (φ) in
/-- The modes of the links of the layer `j` among all modes. -/
private def ringLayer (j : ZMod N) :
    SiteMode X E (Fin 2) (Fin 2) ↪ SiteMode V' E' (Fin 2) (Fin 2) :=
  (layerModes (n := fun _ : X ↦ Fin 2) (r := fun _ : E ↦ Fin 2) (s := fun _ : E ↦ Fin 2) j).trans
    (relabelModes (n := fun _ : V' ↦ Fin 2) (r := fun _ : E' ↦ Fin 2) (s := fun _ : E' ↦ Fin 2)
      φ.vertex φ.link).toEmbedding

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype V'] [DecidableEq V']
  [Fintype E'] [DecidableEq E'] [NeZero N] in
private theorem image_ringRow (hφ : ∀ e, φ.rev e = false) (x : X) (j : ZMod N) :
    ringRow φ j '' vertexModes Γ x = vertexModes Λ' (φ.vertex (x, j)) := by
  rw [ringRow, Function.Embedding.coe_trans, Set.image_comp, image_rowModes_vertexModes]
  exact image_relabelModes_vertexModes φ hφ (x, j)

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype V'] [DecidableEq V']
  [Fintype E'] [DecidableEq E'] [NeZero N] in
private theorem label_ringRow (hdir : ∀ e, dir' (φ.link e) = dir e.1) (j : ZMod N) :
    ∀ i, label dir' (ringRow φ j i) = label dir i
  | .inl _ => rfl
  | .inr (.inl ⟨e, _⟩) => congrArg (fun b : Bool ↦ if b then (4 : Fin 5) else 3) (hdir (e, _))
  | .inr (.inr ⟨e, _⟩) => congrArg (fun b : Bool ↦ if b then (2 : Fin 5) else 1) (hdir (e, _))

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [Fintype V'] [DecidableEq V']
  [Fintype E'] [DecidableEq E'] [NeZero N] in
private theorem component_ringRow (j : ZMod N) :
    ∀ i, component (ringRow φ j i) = component i
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr _) => rfl

/-- **The state with one matrix `T` at every vertex on a ring of layers** is, up to the names of the
vertices and links, the state joined from the states of the layers, if the isomorphism preserves
the orientation and the direction of the links and the two sublattices. -/
theorem isRelabelling_unroll_legState (hT : IsLegForm T) (hφ : ∀ e, φ.rev e = false)
    (hdir : ∀ e, dir' (φ.link e) = dir e.1) (heven : ∀ x, even' (φ.vertex x) ↔ even x.1) :
    IsRelabelling φ.vertex φ.link (unroll C fun _ : ZMod N ↦ legState dir hbip hT)
      (legState dir' hbip' hT) := by
  constructor
  · rintro ⟨x, j⟩
    refine (embedModes_embedModes _ _ _).trans (embedModes_gaussianVertexOp (ringRow φ j)
      (image_ringRow hφ x j) fun i k i' k' hi hk ↦ ?_)
    rw [vertexMatrix_leg_apply dir hT x i k, vertexMatrix_leg_apply dir' hT _ i' k', ← hi, ← hk,
      label_ringRow hdir, label_ringRow hdir, component_ringRow, component_ringRow]
  · rintro ⟨e, j⟩
    exact (embedModes_embedModes _ _ _).trans (embedModes_gaussianBondOp (ringLayer φ j)
      (Equiv.refl _) (by rintro (i | i) <;> rfl) (singletBond 1))
  · intro e
    have h : even' (Λ'.src (φ.link e)) ↔ even (Γ.src e.1) := by
      rw [φ.src_link, hφ]
      exact heven _
    change stagger (¬even' (Λ'.src (φ.link e))) doublet = stagger (¬even (Γ.src e.1)) doublet
    by_cases h1 : even (Γ.src e.1)
    · rw [stagger_of_neg (not_not.mpr h1), stagger_of_neg (not_not.mpr (h.mpr h1))]
    · rw [stagger_of_pos h1, stagger_of_pos (h.not.mpr h1)]

end Graph

/-! ### The torus -/

section Torus

variable {M N k : ℕ} [NeZero M] [NeZero N] [NeZero k] {T : Matrix (Fin 5) (Fin 5) ℂ}

/-- **The state with one matrix `T` at every vertex of a torus** with even side lengths and the
chessboard pattern of the two sublattices. For `T = T(t, x, z)` on a square torus it is
`LGT.PlaquetteExpansion.torusState`. Source: arXiv:1607.08115, lines 283–327 and 468–488. -/
def chessState (hM : Even M) (hN : Even N) (hT : IsLegForm T) :
    Staggered (rectangularTorus M N) (chessboard M N) doublet fun _ ↦ doublet :=
  legState (Λ := rectangularTorus M N) Prod.snd (chessboard_dst hM hN) hT

/-- On a square torus with the matrix `T(t, x, z)` the state is the one of the source. -/
theorem torusState_eq_chessState (hM : Even M) (η t x z : ℂ) :
    torusState (L := M) (even := chessboard M M) (chessboard_dst hM hM) η t x z =
      chessState hM hM (isLegForm_sourceMatrix η t x z) :=
  rfl

/-- **The state on the torus with `N k` rows is the state on the ring of `N` blocks of `k` rows.**
The number of rows of a block is even, so that all blocks have the same pattern. -/
theorem isRelabelling_unroll_chessState (hM : Even M) (hk : Even k) (hT : IsLegForm T) :
    IsRelabelling (rectangularTorusCover M k N).vertex (rectangularTorusCover M k N).link
      (unroll (rowCut M k) fun _ : ZMod N ↦ chessState hM hk hT)
      (chessState hM (hk.mul_left N) hT) :=
  isRelabelling_unroll_legState hT (fun _ ↦ rfl) (fun _ ↦ rfl) (chessboard_blockVertex hk)

variable (hM : Even M) (hN : Even N) (hk : Even k) (hT : IsLegForm T) (l : ℕ) (a : ZMod M) (w : ℕ)

/-- **The expectation value of the rectangle** of width `w` and height `h` with the lower left
corner `x`, for the gauge field in the representation of spin `l / 2`, in the state with the virtual
modes projected out. Source: arXiv:1607.08115, lines 323–327, 944–949 and 1516–1525. -/
def rectangleValue (x : ZMod M × ZMod N) (w h : ℕ) : ℂ :=
  expect ((compactSystem (fun _ : (ZMod M × ZMod N) × Bool ↦ Fin 2) (fun _ ↦ Fin 2)
      (rectangularTorus M N) (fun x ↦ stagger (chessboard M N x) doublet) haarSU2
      (continuous_wignerHom l)).wilsonLoop (rectangleLoop x w h))
    (((chessState hM hN hT).memLp_projectedState haarSU2
      (fun _ ↦ continuous_stagger_doublet _) 2).toLp _)

/-- The expectation value in the state before the projection of the virtual modes. -/
theorem rectangleValue_eq_gaugedStateL2 (x : ZMod M × ZMod N) (w h : ℕ) :
    rectangleValue hM hN hT l x w h =
      expect ((compactSystem (fun _ : (ZMod M × ZMod N) × Bool ↦ Fin 2) (fun _ ↦ Fin 2)
        (rectangularTorus M N) (fun x ↦ stagger (chessboard M N x) doublet) haarSU2
        (continuous_wignerHom l)).wilsonLoop (rectangleLoop x w h))
      ((chessState hM hN hT).gaugedStateL2 haarSU2 fun _ ↦ continuous_stagger_doublet _) := by
  unfold rectangleValue chessState legState staggeredState staggeredGaussian
  exact expect_wilsonLoop_projectedState haarSU2 _ _ _

/-- **The rectangles of height `k (t + 1)` on the torus with `(t + 2 + s) k` rows** are those of the
ring of `t + 2 + s` blocks. -/
theorem rectangleValue_eq_rectangleExpect (t s : ℕ) :
    rectangleValue hM (hk.mul_left (t + 2 + s)) hT l (a, ((k - 1 : ℕ) : ZMod ((t + 2 + s) * k))) w
        (k * (t + 1)) =
      (chessState hM hk hT).rectangleExpect haarSU2 (mem_rowCut a) (closingPath a)
        (closingPath_notMem a) (mem_rowCut (a + (w : ZMod M))) (closingPath (a + (w : ZMod M)))
        (closingPath_notMem _) (rightPath w (a, -1)) (rightPath w (a, -1)) (rightPath_notMem w _)
        (rightPath_notMem w _) (continuous_wignerHom l) (fun _ ↦ continuous_stagger_doublet _)
        t s := by
  rw [rectangleValue_eq_gaugedStateL2]
  exact (isRelabelling_unroll_chessState (N := t + 2 + s) hM hk hT).expect_wilsonLoop haarSU2
    (continuous_wignerHom l) (fun _ ↦ continuous_stagger_doublet _)
    (fun _ ↦ continuous_stagger_doublet _) _ _
    fun g ↦ holonomy_rectangleLoop_eq_rectangle g a w (t + 1)

omit [NeZero M] [NeZero N] in
/-- The holonomy of a translated rectangle in the translated gauge field. -/
private theorem holonomy_rectangleLoop_add {G : Type*} [Group G] (α : G →* G)
    (v x : ZMod M × ZMod N) (w h : ℕ) (g : (ZMod M × ZMod N) × Bool → G) :
    (rectangleLoop (x + v) w h).holonomy ((rectangularTorusTranslation M N v).mapConfig α g) =
      α ((rectangleLoop x w h).holonomy g) := by
  have h1 : ∀ e : (ZMod M × ZMod N) × Bool,
      (rectangularTorusTranslation M N v).mapConfig α g (e.1 + v, e.2) = α (g e) :=
    fun e ↦ (Lattice.Iso.mapConfig_link _ α g e).trans (ite_eq_right Bool.false_ne_true)
  have hr : ∀ (y : ZMod M × ZMod N) (w : ℕ), (rightPath w (y + v)).holonomy
      ((rectangularTorusTranslation M N v).mapConfig α g) = α ((rightPath w y).holonomy g) := by
    intro y w
    rw [holonomy_rightPath, holonomy_rightPath, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← h1]
    exact congrArg _ (Prod.ext (Prod.ext (add_right_comm _ _ _) rfl) rfl)
  have hu : ∀ (y : ZMod M × ZMod N) (w : ℕ), (upPath w (y + v)).holonomy
      ((rectangularTorusTranslation M N v).mapConfig α g) = α ((upPath w y).holonomy g) := by
    intro y w
    rw [holonomy_upPath, holonomy_upPath, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
    rw [Function.comp_apply, ← h1]
    exact congrArg _ (Prod.ext (Prod.ext rfl (add_right_comm _ _ _)) rfl)
  have e1 : (((x + v).1 + (w : ZMod M), (x + v).2) : ZMod M × ZMod N) =
      (x.1 + (w : ZMod M), x.2) + v := Prod.ext (add_right_comm _ _ _) rfl
  have e2 : (((x + v).1, (x + v).2 + (h : ZMod N)) : ZMod M × ZMod N) =
      (x.1, x.2 + (h : ZMod N)) + v := Prod.ext rfl (add_right_comm _ _ _)
  have h2 := hu (x.1 + (w : ZMod M), x.2) h
  have h3 := hr (x.1, x.2 + (h : ZMod N)) w
  rw [← e1] at h2
  rw [← e2] at h3
  rw [holonomy_rectangleLoop, holonomy_rectangleLoop, h2, h3, hr, hu]
  simp only [map_mul, map_inv]

/-- The characters of `SU(2)` are invariant under the charge conjugation, which is the conjugation
by `ε`. -/
private theorem trace_wignerHom_sublatticeAut (b : Bool) (g : SU2) :
    (wignerHom l (sublatticeAut b g)).trace = (wignerHom l g).trace := by
  cases b
  · have hε : ε ∈ specialUnitaryGroup (Fin 2) ℂ := by
      refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [ε, Matrix.mul_apply, star_eq_conjTranspose]
      · simp [ε, det_fin_two]
    have h : chargeConj g = ⟨ε, hε⟩ * g * (⟨ε, hε⟩ : SU2)⁻¹ := by
      refine eq_mul_inv_of_mul_eq (Subtype.ext ?_)
      have h1 := ε_mul_stagger False g
      rw [stagger_of_pos not_false, stagger_of_neg not_false, ← doublet_chargeConj] at h1
      exact h1.symm
    change (wignerHom l (chargeConj g)).trace = _
    rw [h, map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  · rfl

/-- **The expectation value of a rectangle does not depend on its corner.** The translations by an
odd number of steps are symmetries together with the charge conjugation, under which the characters
of `SU(2)` are invariant. -/
theorem rectangleValue_add (v x : ZMod M × ZMod N) (w h : ℕ) :
    rectangleValue hM hN hT l (x + v) w h = rectangleValue hM hN hT l x w h := by
  rw [rectangleValue_eq_gaugedStateL2, rectangleValue_eq_gaugedStateL2, expect_wilsonLoop,
    expect_wilsonLoop, ← CompactGroup.integral_mapConfig haarSU2 (rectangularTorusTranslation M N v)
      (translationAut v)]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  have h1 := (isSymmetry_translation (chessboard_dst hM hN) hT v).density_mapConfig haarSU2
    (conjTranspose_isoMatrix_mul_self _ (fun _ ↦ by simp) (fun _ ↦ by simp) fun _ ↦ by simp)
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) g
  have h2 := holonomy_rectangleLoop_add ((translationAut v).toMulEquiv : SU2 →* SU2) v x w h g
  exact congrArg₂ (fun a b ↦ a * ((b : ℝ) : ℂ)) ((congrArg (fun a ↦ (wignerHom l a).trace)
    h2).trans (trace_wignerHom_sublatticeAut l _ _)) h1

variable {l₀ κ : ℂ} {v : Module.End ℂ (Fock (SiteMode (ZMod M × ZMod k)
    ((ZMod M × ZMod k) × Bool) (Fin 2) (Fin 2)))}
  {u : Module.Dual ℂ (Module.End ℂ (Fock (SiteMode (ZMod M × ZMod k)
    ((ZMod M × ZMod k) × Bool) (Fin 2) (Fin 2))))}

/-- **The rectangles on a torus with fixed circumference `M` and a growing number of rows**
converge, if the averaged operator of `k` rows has a simple dominant eigenvalue. Source:
arXiv:1607.08115, lines 1255–1271 and 1516–1525. -/
theorem tendsto_rectangleValue
    (h : ((chessState hM hk hT).averagedRow (rowCut M k) (noObservable _ _ _)
      haarSU2).IsDominantPair l₀ v u) (t : ℕ) :
    Tendsto (fun s ↦ rectangleValue hM (hk.mul_left (t + 2 + s)) hT l
      (a, ((k - 1 : ℕ) : ZMod ((t + 2 + s) * k))) w (k * (t + 1))) atTop
      (𝓝 ((chessState hM hk hT).rectangleLimit (rowCut M k) haarSU2 (wignerHom l) (closingPath a)
        (closingPath (a + (w : ZMod M))) (rightPath w (a, -1)) (rightPath w (a, -1)) l₀ v u t)) :=
  ((chessState hM hk hT).tendsto_expect_rectangle haarSU2 (mem_rowCut a) (closingPath a)
    (closingPath_notMem a) (mem_rowCut (a + (w : ZMod M))) (closingPath (a + (w : ZMod M)))
    (closingPath_notMem _) (rightPath w (a, -1)) (rightPath w (a, -1)) (rightPath_notMem w _)
    (rightPath_notMem w _) (continuous_wignerHom l) (fun _ ↦ continuous_stagger_doublet _) h
    t).congr fun s ↦ (rectangleValue_eq_rectangleExpect hM hk hT l a w t s).symm

variable {Q : Module.End ℂ (Fin (l + 1) × Fin (l + 1) → Module.End ℂ (Fock (SiteMode
    (ZMod M × ZMod k) ((ZMod M × ZMod k) × Bool) (Fin 2) (Fin 2))))}

/-- **The static potential at fixed circumference, with hypotheses on the spectra alone.** Let the
averaged operator of `k` rows have a simple dominant eigenvalue `λ₀`, let `κ` be a semisimple
dominant eigenvalue of the operator with the two vertical lines above `a` and `a + w`, with spectral
projection `Q`, and let the overlap with the horizontal ends of the rectangle not vanish. Then the
expectation values of the rectangles of width `w` and height `h = k (t + 1)` converge, for a growing
number of rows, to numbers `W(t)` with `-log |W(t)| / h → -log (|κ| / |λ₀|) / k ≥ 0`. Source:
arXiv:1607.08115, lines 1255–1271, 1389–1404 and 1516–1525; for the relation to the rate printed
there see `LGTLean.States.PEPS.Fermionic.RowTransferLimit`. -/
theorem exists_potential
    (h : ((chessState hM hk hT).averagedRow (rowCut M k) (noObservable _ _ _)
      haarSU2).IsDominantPair l₀ v u)
    (hκ : ((chessState hM hk hT).lineOperator (rowCut M k) haarSU2 (wignerHom l) (closingPath a)
      (closingPath (a + (w : ZMod M)))).IsDominantProjection κ Q)
    (hQ : lineBra u ((chessState hM hk hT).lowerEnd (e₁ := ((a, -1), true))
        (e₂ := ((a + (w : ZMod M), -1), true)) (rowCut M k) haarSU2 (wignerHom l)
        (rightPath w (a, -1)))
      (Q fun z ↦ (chessState hM hk hT).upperEnd (rowCut M k) haarSU2 (wignerHom l) (closingPath a)
        (closingPath (a + (w : ZMod M))) (rightPath w (a, -1)) z v) ≠ 0) :
    ∃ W : ℕ → ℂ,
      (∀ t, Tendsto (fun s ↦ rectangleValue hM (hk.mul_left (t + 2 + s)) hT l
        (a, ((k - 1 : ℕ) : ZMod ((t + 2 + s) * k))) w (k * (t + 1))) atTop (𝓝 (W t))) ∧
      Tendsto (fun t : ℕ ↦ -Real.log ‖W t‖ / (k * (t + 1) : ℕ)) atTop
        (𝓝 (-Real.log (‖κ‖ / ‖l₀‖) / k)) ∧
      0 ≤ -Real.log (‖κ‖ / ‖l₀‖) / k := by
  refine ⟨_, tendsto_rectangleValue hM hk hT l a w h, ?_, ?_⟩
  · have h1 := (chessState hM hk hT).tendsto_neg_log_rectangleLimit haarSU2 (closingPath a)
      (closingPath (a + (w : ZMod M))) (rightPath w (a, -1)) (rightPath w (a, -1))
      (h.isDominantExp 0).1 hκ hQ
    have h2 : Tendsto (fun t : ℕ ↦ ((t : ℝ) / (t + 1)) / k) atTop (𝓝 (1 / k)) :=
      tendsto_natCast_div_add_atTop (1 : ℝ) |>.div_const _
    have h3 := h1.mul h2
    rw [mul_one_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  · have h1 := (chessState hM hk hT).norm_lineEigenvalue_le haarSU2 (mem_rowCut a) (closingPath a)
      (closingPath_notMem a) (mem_rowCut (a + (w : ZMod M))) (closingPath (a + (w : ZMod M)))
      (closingPath_notMem _) (rightPath w (a, -1)) (rightPath w (a, -1)) (rightPath_notMem w _)
      (rightPath_notMem w _) (continuous_wignerHom l) (fun _ ↦ continuous_stagger_doublet _)
      (wignerHom_mem_unitaryGroup l) h hκ hQ
    refine div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by positivity) ?_)) (Nat.cast_nonneg k)
    exact div_le_one_of_le₀ h1 (norm_nonneg _)

end Torus

end SU2

end FermionicPEPS

end LGT

end
