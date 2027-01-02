/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ResolvedWeight
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A negative term in three dimensions

arXiv:1811.02817, equation `final_form` (TeX line 189), states `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0`. This
file shows that the inequality fails in three dimensions for `SU(2)`: on every periodic lattice of
dimension `d ≥ 3` and extent `L ≥ 3` there are occupation numbers `0` and `1` and labels `λ_ℓ` with

`W(n, n̄, {λ_ℓ}) = -2^{-17}`  (`resolvedWeight_cubes`).

**The configuration.** Three elementary cubes meet at a site, and any two of them share one link at
this site and no plaquette. The 18 plaquettes of their boundaries are occupied once, with the
outward orientation. The three shared links have two forward and two backward strands, the other
links of the cubes have one of each. Every label is the sign representation, which is the only one
for one strand.

**The value.** For `U` in `SU(2)` the antisymmetrizer on the two forward strands of a shared link
gives `(1/2) ε ε det U = ∫ V V dV`. So the term equals the integral of the product of the 18 traces
in which the forward strands of the shared links carry new independent variables `V`
(`insertion_antisymmetrizer`). As `tr g = tr g⁻¹` in `SU(2)`, the 18 traces are glued along 17 links
to the word `c c`, and `∫ tr(C²) dC = -1`.
-/

open MeasureTheory Finset

namespace LGT.DualWeights

/-! ### Two integrals over `SU(2)` -/

section Two

/-- The conjugate entries of a matrix of `SU(2)` are its entries, up to order and sign. -/
theorem conj_entry_two (U : SU 2) (a b : Fin 2) :
    (starRingEnd ℂ) (entry U a b) = (if a = b then 1 else -1) * entry U (1 - a) (1 - b) := by
  have hdet := U.2.2
  change (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 at hdet
  have h : (U : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    have h1 : (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2.1
    have h2 : (U : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.adjugate_mul, hdet, one_smul]
    exact (left_inv_eq_right_inv h2 h1).symm
  have h3 := congrFun (congrFun h b) a
  rw [Matrix.adjugate_fin_two] at h3
  change (starRingEnd ℂ) (entry U a b) = _ at h3
  rw [h3]
  fin_cases a <;> fin_cases b <;> simp [entry]

/-- `∫ V_{ab} V_{cd} dV = (1/2) ε_{ac} ε_{bd}`, written as half the determinant of the entries of
any `U` in `SU(2)`. -/
theorem integral_entry_mul_entry (U : SU 2) (a b c d : Fin 2) :
    ∫ V, entry V a b * entry V c d ∂haar 2 =
      (2 : ℂ)⁻¹ * (entry U a b * entry U c d - entry U a d * entry U c b) := by
  have h (V : SU 2) : entry V a b * entry V c d =
      (if c = d then 1 else -1) * (entry V a b * (starRingEnd ℂ) (entry V (1 - c) (1 - d))) := by
    rw [conj_entry_two]
    fin_cases c <;> fin_cases d <;> simp
  have hdet := U.2.2
  change (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 at hdet
  rw [Matrix.det_fin_two] at hdet
  change entry U 0 0 * entry U 1 1 - entry U 0 1 * entry U 1 0 = 1 at hdet
  rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_const_mul,
    integral_entry_mul_conj le_rfl]
  clear h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;>
    first
      | ring1
      | linear_combination hdet
      | linear_combination -hdet
      | linear_combination (-(2 : ℂ)⁻¹) * hdet
      | linear_combination (2 : ℂ)⁻¹ * hdet

theorem tr_inv_two (U : SU 2) : tr U⁻¹ = tr U := by
  change ∑ a, entry U⁻¹ a a = ∑ a, entry U a a
  simp only [entry_inv, conj_entry_two, Fin.sum_univ_two]
  simp [add_comm]

theorem loop_invRev {α : Type*} (V : α → SU 2) (w : List (α × Bool)) :
    loop V (FreeGroup.invRev w) = loop V w := by
  have h : value V (FreeGroup.invRev w) = (value V w)⁻¹ := by
    have h1 := congrArg (FreeGroup.lift V) (FreeGroup.inv_mk (L := w))
    rw [map_inv, FreeGroup.lift_mk, FreeGroup.lift_mk] at h1
    exact h1.symm
  rw [loop, h, tr_inv_two, loop]

/-- **The antisymmetrizer on at most two forward strands** of a link with variable `U` in `SU(2)`:
two strands get a new independent variable, one strand keeps `U`. -/
theorem sum_antisymmetrizer {T : Type*} [Fintype T] [DecidableEq T] (hT : Fintype.card T ≤ 2)
    (U : SU 2) (r q : T → Fin 2) :
    ∑ π : Equiv.Perm T, (antisymmetrizer T).coeff π * ∏ s, entry U (r (π s)) (q s) =
      ∫ V, ∏ s, entry (if Fintype.card T = 2 then V else U) (r s) (q s) ∂haar 2 := by
  have hcoeff (π : Equiv.Perm T) : (antisymmetrizer T).coeff π =
      (Fintype.card (Equiv.Perm T) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ) := by
    simp [antisymmetrizer, Finsupp.finsetSum_apply, Finsupp.single_apply]
  by_cases h2 : Fintype.card T = 2
  · obtain ⟨e⟩ : Nonempty (Fin 2 ≃ T) := ⟨(Fintype.equivFinOfCardEq h2).symm⟩
    simp only [hcoeff, h2, ite_true, mul_assoc]
    rw [← mul_sum, Fintype.card_perm, h2]
    have h3 : ∑ π : Equiv.Perm T, (Equiv.Perm.sign π : ℂ) * ∏ s, entry U (r (π s)) (q s) =
        (Matrix.of fun i j ↦ entry U (r (e i)) (q (e j))).det := by
      rw [Matrix.det_apply', ← Equiv.sum_comp e.permCongr]
      refine sum_congr rfl fun π _ ↦ ?_
      rw [Equiv.Perm.sign_permCongr, ← Equiv.prod_comp e]
      simp
    rw [h3, Matrix.det_fin_two]
    simp only [← Equiv.prod_comp e, Fin.prod_univ_two, integral_entry_mul_entry U, Matrix.of_apply]
    norm_num
  · have : Subsingleton T := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    simp only [h2, ite_false, integral_const, probReal_univ, one_smul]
    rw [Fintype.sum_unique, hcoeff]
    simp

end Two

/-! ### The antisymmetric term as an integral of traces -/

section Doubling

variable {d L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The link variables, replaced by `V` on the links with two forward strands. -/
def replaced (f : ι → Plaquette d L × Bool) (U V : Link d L → SU 2) (e : Link d L) : SU 2 :=
  if Fintype.card (Forward f e) = 2 then V e else U e

/-- The product over the forward strands of one link, as a function of the new variable `W` of this
link. -/
noncomputable def linkFactor (f : ι → Plaquette d L × Bool) (U : Link d L → SU 2)
    (c : ι → Fin 4 → Fin 2) (e : Link d L) (W : SU 2) : ℂ :=
  ∏ s : Forward f e, entry (if Fintype.card (Forward f e) = 2 then W else U e)
    (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))

omit [NeZero L] in
theorem insertion_antisymmetrizer (f : ι → Plaquette d L × Bool)
    (e : Link d L) (hf : Fintype.card (Forward f e) ≤ 2) (U : Link d L → SU 2)
    (c : ι → Fin 4 → Fin 2) :
    insertion f e (antisymmetrizer (Forward f e)) (U e : Matrix (Fin 2) (Fin 2) ℂ) c =
      ∫ W, linkFactor f U c e W ∂haar 2 :=
  sum_antisymmetrizer hf (U e) (fun s ↦ c s.1.1 (rowCorner s.1.2)) fun s ↦ c s.1.1 (colCorner s.1.2)

omit [DecidableEq ι] in
theorem prod_replaced (f : ι → Plaquette d L × Bool) (U V : Link d L → SU 2)
    (c : ι → Fin 4 → Fin 2) :
    (∏ e, ∏ s : Forward f e, (replaced f U V e : Matrix (Fin 2) (Fin 2) ℂ)
      (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))) =
    ∏ e, linkFactor f U c e (V e) := rfl

/-- **The term of the sign representations.** If no link has more than two forward strands, it is
the integral of the product of the traces with independent variables on the forward strands of the
doubly occupied links. -/
theorem resolvedIntegrand_antisymmetrizer (f : ι → Plaquette d L × Bool)
    (hf : ∀ e, Fintype.card (Forward f e) ≤ 2) (U : Link d L → SU 2) :
    resolvedIntegrand f (fun e ↦ antisymmetrizer (Forward f e))
        (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ)) =
      ∫ V, ∏ i, faceTrace (f i) (fun e ↦ (replaced f U V e : Matrix (Fin 2) (Fin 2) ℂ))
        (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ)) ∂linkMeasure 2 (Link d L) := by
  simp only [← sum_forward_mul_backward]
  have hc (e : Link d L) (a b : Fin 2) : Continuous fun V : Link d L → SU 2 ↦
      (replaced f U V e : Matrix (Fin 2) (Fin 2) ℂ) a b := by
    unfold replaced
    split_ifs
    · exact (continuous_entry a b).comp (continuous_apply e)
    · exact continuous_const
  have hcont (c : ι → Fin 4 → Fin 2) : Continuous fun V : Link d L → SU 2 ↦
      (∏ e, ∏ s : Forward f e, (replaced f U V e : Matrix (Fin 2) (Fin 2) ℂ)
        (c s.1.1 (rowCorner s.1.2)) (c s.1.1 (colCorner s.1.2))) *
          backward f (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ)) c :=
    (continuous_finsetProd _ fun e _ ↦ continuous_finsetProd _ fun s _ ↦ hc _ _ _).mul
      continuous_const
  refine Eq.trans ?_ (integral_finsetSum _ fun c _ ↦ integrable_link (hcont c)).symm
  refine sum_congr rfl fun c _ ↦ ?_
  rw [integral_mul_const]
  congr 1
  simp only [prod_replaced]
  refine Eq.trans ?_ (integral_fintype_prod_eq_prod (linkFactor f U c)).symm
  exact prod_congr rfl fun e _ ↦ insertion_antisymmetrizer f e (hf e) U c

/-- The two sets of variables `U` and `V` are the variables of the disjoint union of two copies of
the links. -/
theorem integral_integral_link {E : Type*} [Fintype E] {F : (E ⊕ E → SU 2) → ℂ}
    (hF : Continuous F) :
    ∫ U, ∫ V, F (Sum.elim U V) ∂linkMeasure 2 E ∂linkMeasure 2 E =
      ∫ W, F W ∂linkMeasure 2 (E ⊕ E) := by
  have h := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : E ⊕ E ↦ SU 2) fun _ ↦ haar 2
  have h1 := h.integral_comp' F
  unfold linkMeasure
  rw [← h1, integral_prod]
  · rfl
  · have hc : Continuous fun p : (E → SU 2) × (E → SU 2) ↦ F (Sum.elim p.1 p.2) := by
      refine hF.comp (continuous_pi fun x ↦ ?_)
      cases x with
      | inl x => exact (continuous_apply x).comp continuous_fst
      | inr x => exact (continuous_apply x).comp continuous_snd
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Doubling

/-! ### Three cubes -/

section Cubes

/-- Labels for the sites of the box `{0, 1, 2}³`: the digits of the label in base three are the
coordinates. -/
abbrev Label3 : Type := Fin 27

/-- A coordinate of a labelled site. -/
def digit3 (v : Label3) (i : Fin 3) : ℕ := v.val / 3 ^ i.val % 3

/-- The neighbour of a labelled site in the direction `i`. -/
def shift3 (v : Label3) (i : Fin 3) : Label3 := Fin.ofNat 27 (v.val + 3 ^ i.val)

theorem digit3_shift : ∀ v i, digit3 v i < 2 →
    ∀ j, digit3 (shift3 v i) j = digit3 v j + if j = i then 1 else 0 := by
  decide +kernel

theorem digit3_injective : ∀ v w : Label3, (∀ i, digit3 v i = digit3 w i) → v = w := by
  decide +kernel

/-- A labelled plaquette with an orientation. -/
abbrev Face3 : Type := (Label3 × {p : Fin 3 × Fin 3 // p.1 < p.2}) × Bool

/-- The link on a side of a labelled plaquette, as in `side`. -/
def side3 (q : Label3 × {p : Fin 3 × Fin 3 // p.1 < p.2}) : Fin 4 → Label3 × Fin 3 :=
  ![(q.1, q.2.1.1), (shift3 q.1 q.2.1.1, q.2.1.2), (shift3 q.1 q.2.1.2, q.2.1.1), (q.1, q.2.1.2)]

/-- The first plaquette. -/
def firstFace3 : Face3 := ((3, ⟨(0, 2), by decide⟩), false)

/-- The other 17 plaquettes. Each comes with a Boolean, which says whether its boundary is run
through backwards in the gluing, and with the letter along which it is glued to the preceding ones.
The letter `.inl e` is the variable `U` of the link `e`, and `.inr e` is the variable `V`. -/
def gluing3 : List (Face3 × Bool × (((Label3 × Fin 3) ⊕ (Label3 × Fin 3)) × Bool)) :=
  [(((0, ⟨(1, 2), by decide⟩), false), false, (.inl (3, 2), true)),
    (((0, ⟨(0, 1), by decide⟩), false), false, (.inl (0, 1), false)),
    (((9, ⟨(0, 1), by decide⟩), true), false, (.inl (12, 0), true)),
    (((0, ⟨(0, 2), by decide⟩), true), false, (.inl (9, 0), true)),
    (((1, ⟨(1, 2), by decide⟩), true), false, (.inl (1, 2), true)),
    (((4, ⟨(1, 2), by decide⟩), false), true, (.inr (4, 2), true)),
    (((13, ⟨(0, 1), by decide⟩), true), true, (.inl (13, 1), false)),
    (((7, ⟨(0, 2), by decide⟩), false), true, (.inl (16, 0), true)),
    (((4, ⟨(0, 1), by decide⟩), false), true, (.inl (7, 0), true)),
    (((5, ⟨(1, 2), by decide⟩), true), true, (.inl (14, 1), false)),
    (((4, ⟨(0, 2), by decide⟩), true), true, (.inl (5, 2), true)),
    (((10, ⟨(0, 1), by decide⟩), false), false, (.inr (13, 0), false)),
    (((13, ⟨(0, 2), by decide⟩), false), false, (.inl (13, 0), true)),
    (((11, ⟨(1, 2), by decide⟩), true), false, (.inl (11, 1), false)),
    (((10, ⟨(0, 2), by decide⟩), true), false, (.inl (10, 0), false)),
    (((19, ⟨(0, 1), by decide⟩), true), false, (.inl (19, 0), false)),
    (((10, ⟨(1, 2), by decide⟩), false), false, (.inl (10, 2), false))]

/-- The 18 plaquettes in the boundaries of the three cubes with the corners `(0, 0, 0)`, `(1, 1, 0)`
and `(1, 0, 1)`, with the outward orientation. -/
def cubes : List Face3 := firstFace3 :: gluing3.map Prod.fst

/-- The list `cubes` consists of the boundaries of three cubes. -/
theorem cubes_perm : cubes.Perm (([0, 4, 10] : List Label3).flatMap fun v ↦
    [((shift3 v 2, ⟨(0, 1), by decide⟩), true), ((v, ⟨(0, 1), by decide⟩), false),
      ((shift3 v 0, ⟨(1, 2), by decide⟩), true), ((v, ⟨(1, 2), by decide⟩), false),
      ((shift3 v 1, ⟨(0, 2), by decide⟩), false), ((v, ⟨(0, 2), by decide⟩), true)]) := by
  decide +kernel

theorem nodup_cubes : (cubes.map Prod.fst).Nodup := by decide +kernel

theorem cubes_mem_box :
    ∀ f ∈ cubes, digit3 f.1.1 f.1.2.1.1 < 2 ∧ digit3 f.1.1 f.1.2.1.2 < 2 := by
  decide +kernel

/-- The forward strands of all links, one entry for each strand. -/
def forwardLinks : List (Label3 × Fin 3) :=
  cubes.flatMap fun f ↦ ((List.finRange 4).filter fun k ↦ isForward f.2 k).map (side3 f.1)

/-- The backward strands of all links. -/
def backwardLinks : List (Label3 × Fin 3) :=
  cubes.flatMap fun f ↦ ((List.finRange 4).filter fun k ↦ !isForward f.2 k).map (side3 f.1)

theorem count_forwardLinks : ∀ e, forwardLinks.count e ≤ 2 := by decide +kernel

theorem forwardLinks_perm : forwardLinks.Perm backwardLinks := by decide +kernel

/-- The letter for a forward strand: the variable `V` if the link has two forward strands. -/
def forwardLetter (e : Label3 × Fin 3) : (Label3 × Fin 3) ⊕ (Label3 × Fin 3) :=
  if forwardLinks.count e = 2 then .inr e else .inl e

/-- The boundary of a labelled plaquette as a word in the variables `U` and `V`. -/
def boundary3 (f : Face3) : List (((Label3 × Fin 3) ⊕ (Label3 × Fin 3)) × Bool) :=
  if f.2 then
    [(forwardLetter (side3 f.1 0), true), (forwardLetter (side3 f.1 1), true),
      (.inl (side3 f.1 2), false), (.inl (side3 f.1 3), false)]
  else
    [(forwardLetter (side3 f.1 3), true), (forwardLetter (side3 f.1 2), true),
      (.inl (side3 f.1 1), false), (.inl (side3 f.1 0), false)]

/-- **The boundaries of the three cubes glue to the word `c c`** with `c = V U⁻¹` for the link `(10,
1)`. -/
theorem glues_cubes : glues [(.inr (10, 1), true), (.inl (10, 1), false)] (boundary3 firstFace3)
    (gluing3.map fun p ↦
      (if p.2.1 then FreeGroup.invRev (boundary3 p.1) else boundary3 p.1, p.2.2)) = true := by
  decide +kernel

end Cubes

/-! ### The cubes in the lattice -/

section Lattice

variable {d L : ℕ}

/-- The site of the lattice with a given label. The coordinates beyond the third vanish. -/
def site3 (d L : ℕ) (v : Label3) : TorusSite d L :=
  fun j ↦ if h : j.val < 3 then (digit3 v ⟨j, h⟩ : ZMod L) else 0

/-- The link of the lattice with a given label. -/
def link3 (hd : 3 ≤ d) (L : ℕ) (e : Label3 × Fin 3) : Link d L :=
  (site3 d L e.1, Fin.castLE hd e.2)

/-- The plaquette of the lattice with a given label. -/
def plaquette3 (hd : 3 ≤ d) (L : ℕ) (f : Label3 × {p : Fin 3 × Fin 3 // p.1 < p.2}) :
    Plaquette d L :=
  (site3 d L f.1, ⟨(Fin.castLE hd f.2.1.1, Fin.castLE hd f.2.1.2), f.2.2⟩)

theorem site3_injective (hd : 3 ≤ d) (hL : 3 ≤ L) : (site3 d L).Injective := by
  intro v w h
  refine digit3_injective v w fun i ↦ ?_
  have h1 := congrFun h (Fin.castLE hd i)
  simp only [site3, Fin.val_castLE, i.isLt, dite_true, Fin.eta] at h1
  have hlt (u : Label3) : digit3 u i < L := (Nat.mod_lt _ (by norm_num)).trans_le hL
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  rwa [Nat.mod_eq_of_lt (hlt v), Nat.mod_eq_of_lt (hlt w)] at h2

theorem link3_injective (hd : 3 ≤ d) (hL : 3 ≤ L) : (link3 hd L).Injective := by
  rintro ⟨v, i⟩ ⟨w, j⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
  exact Prod.ext (site3_injective hd hL h1) (Fin.castLE_injective hd h2)

theorem site3_shift (hd : 3 ≤ d) (v : Label3) (i : Fin 3) (h : digit3 v i < 2) :
    site3 d L (shift3 v i) = site3 d L v + Pi.single (Fin.castLE hd i) 1 := by
  funext j
  by_cases hj : j.val < 3
  · have hij : (j = Fin.castLE hd i) ↔ ((⟨j, hj⟩ : Fin 3) = i) := by
      simp [Fin.ext_iff]
    simp only [site3, hj, dite_true, Pi.add_apply, digit3_shift v i h, Pi.single_apply, hij]
    split_ifs <;> simp
  · have hij : j ≠ Fin.castLE hd i := by
      rintro rfl; exact hj i.isLt
    simp [site3, hj, hij]

theorem side_plaquette3 (hd : 3 ≤ d) (q : Label3 × {p : Fin 3 × Fin 3 // p.1 < p.2})
    (h1 : digit3 q.1 q.2.1.1 < 2) (h2 : digit3 q.1 q.2.1.2 < 2) (k : Fin 4) :
    side (plaquette3 hd L q) k = link3 hd L (side3 q k) := by
  fin_cases k <;> simp [side, side3, plaquette3, link3, site3_shift hd _ _ h1, site3_shift hd _ _
h2]

/-- The oriented plaquettes of the three cubes in the lattice. -/
def cubesIn (hd : 3 ≤ d) (L : ℕ) : List (Plaquette d L × Bool) :=
  cubes.map fun f ↦ (plaquette3 hd L f.1, f.2)

/-- The occupation numbers `n`: one on the plaquettes with positive orientation. -/
def cubesOccupation (hd : 3 ≤ d) (L : ℕ) (p : Plaquette d L) : ℕ := (cubesIn hd L).count (p, true)

/-- The occupation numbers `n̄`: one on the plaquettes with negative orientation. -/
def cubesOccupationBar (hd : 3 ≤ d) (L : ℕ) (p : Plaquette d L) : ℕ :=
  (cubesIn hd L).count (p, false)

variable [NeZero L]

theorem prod_cubes {M : Type*} [CommMonoid M] (hd : 3 ≤ d) (F : Plaquette d L × Bool → M) :
    ∏ s : Copies (cubesOccupation hd L) (cubesOccupationBar hd L), F s.face =
      (cubes.map fun f ↦ F (plaquette3 hd L f.1, f.2)).prod := by
  have h : ((cubesIn hd L).map F).prod = ∏ q, F q ^ (cubesIn hd L).count q := by
    rw [Finset.prod_list_map_count,
      show (instBEqOfDecidableEq : BEq (Plaquette d L × Bool)) = instBEqProd from
        lawful_beq_subsingleton _ _]
    refine Finset.prod_subset (f := fun q ↦ F q ^ (cubesIn hd L).count q)
      (subset_univ (cubesIn hd L).toFinset) ?_
    intro q _ hq
    rw [List.count_eq_zero_of_not_mem (by simpa using hq), pow_zero]
  rw [cubesIn, List.map_map] at h
  refine Eq.trans ?_ h.symm
  refine (prod_copies _ _ F).trans (Eq.trans ?_ (Fintype.prod_prod_type _).symm)
  exact prod_congr rfl fun p _ ↦
    (Fintype.prod_bool fun b ↦ F (p, b) ^ (cubesIn hd L).count (p, b)).symm

theorem sum_cubes (hd : 3 ≤ d) (F : Plaquette d L × Bool → ℕ) :
    ∑ s : Copies (cubesOccupation hd L) (cubesOccupationBar hd L), F s.face =
      (cubes.map fun f ↦ F (plaquette3 hd L f.1, f.2)).sum := by
  have h := congrArg Multiplicative.toAdd
    (prod_cubes (L := L) hd fun q ↦ Multiplicative.ofAdd (F q))
  rw [toAdd_prod, toAdd_list_sum, List.map_map] at h
  exact h

/-- The oriented plaquettes of the copies that belong to the three cubes. -/
abbrev cubesFace (hd : 3 ≤ d) (L : ℕ) [NeZero L] :
    Copies (cubesOccupation hd L) (cubesOccupationBar hd L) → Plaquette d L × Bool := Copies.face

/-- The number of forward strands of a link. -/
theorem card_forward (hd : 3 ≤ d) (e : Link d L) :
    Fintype.card (Forward (cubesFace hd L) e) =
      (forwardLinks.map (link3 hd L)).count e := by
  have h1 : Fintype.card
      (Forward (cubesFace hd L) e) =
      ∑ s : Copies (cubesOccupation hd L) (cubesOccupationBar hd L),
        ∑ k, if isForward s.face.2 k = true ∧ side s.face.1 k = e then 1 else 0 := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  rw [h1, sum_cubes hd fun q ↦ ∑ k, if isForward q.2 k = true ∧ side q.1 k = e then 1 else 0,
    forwardLinks, List.map_flatMap, List.count_flatMap]
  congr 1
  refine List.map_congr_left fun f hf ↦ ?_
  obtain ⟨hf1, hf2⟩ := cubes_mem_box f hf
  simp only [side_plaquette3 hd f.1 hf1 hf2, Function.comp_apply]
  obtain ⟨q, b⟩ := f
  have ht : (List.finRange 4).filter (fun k ↦ isForward true k) = [0, 1] := by decide
  have hff : (List.finRange 4).filter (fun k ↦ isForward false k) = [2, 3] := by decide
  cases b
  · simp only [hff, List.map_cons, List.map_nil, List.count_cons, List.count_nil, Fin.sum_univ_four]
    simp [isForward]
    try ring
  · simp only [ht, List.map_cons, List.map_nil, List.count_cons, List.count_nil, Fin.sum_univ_four]
    simp [isForward]
    try ring

theorem card_forward_le (hd : 3 ≤ d) (hL : 3 ≤ L) (e : Link d L) :
    Fintype.card (Forward (cubesFace hd L) e)
      ≤ 2 := by
  rw [card_forward]
  by_cases he : e ∈ forwardLinks.map (link3 hd L)
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
    rw [List.count_map_of_injective _ _ (link3_injective hd hL)]
    exact count_forwardLinks x
  · rw [List.count_eq_zero_of_not_mem he]
    exact Nat.zero_le _

/-- The labels `λ_ℓ` of the term: the sign representation at every link. -/
noncomputable def signLabels (n nbar : Plaquette d L → ℕ) : Labels n nbar :=
  fun _ ↦ antisymmetrizerBlock _

/-- The trace of a plaquette of the cubes, with the new variables on the shared links, is the trace
of a word in the two sets of variables. -/
theorem faceTrace_cubes (hd : 3 ≤ d) (hL : 3 ≤ L) (U V : Link d L → SU 2) (f : Face3)
    (hf : f ∈ cubes) :
    faceTrace (plaquette3 hd L f.1, f.2)
        (fun e ↦ (replaced (cubesFace hd L)
          U V e : Matrix (Fin 2) (Fin 2) ℂ)) (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ)) =
      loop (Sum.elim U V ∘ Sum.map (link3 hd L) (link3 hd L)) (boundary3 f) := by
  obtain ⟨hf1, hf2⟩ := cubes_mem_box f hf
  have h (x : Label3 × Fin 3) :
      replaced (cubesFace hd L) U V
        (link3 hd L x) =
      Sum.elim U V (Sum.map (link3 hd L) (link3 hd L) (forwardLetter x)) := by
    rw [replaced, card_forward, List.count_map_of_injective _ _ (link3_injective hd hL),
      forwardLetter]
    split_ifs <;> rfl
  simp only [faceTrace, side_plaquette3 hd f.1 hf1 hf2, trace_word, h]
  obtain ⟨q, b⟩ := f
  cases b <;> simp [boundary3, loop, value, mul_assoc]

theorem resolvedIntegrand_cubes (hd : 3 ≤ d) (hL : 3 ≤ L) (U : Link d L → SU 2) :
    resolvedIntegrand (cubesFace hd L) (fun e ↦ antisymmetrizer (Forward (cubesFace hd L) e))
        (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ)) =
      ∫ V, (cubes.map fun f ↦
        loop (Sum.elim U V ∘ Sum.map (link3 hd L) (link3 hd L)) (boundary3 f)).prod
          ∂linkMeasure 2 (Link d L) := by
  rw [resolvedIntegrand_antisymmetrizer _ (card_forward_le hd hL) U]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have h := prod_cubes hd fun q ↦ faceTrace q
    (fun e ↦ (replaced (cubesFace hd L) U V e : Matrix (Fin 2) (Fin 2) ℂ))
      (fun e ↦ (U e : Matrix (Fin 2) (Fin 2) ℂ))
  rw [List.map_congr_left fun f hf ↦ faceTrace_cubes hd hL U V f hf] at h
  exact h

/-- The traces of the faces and of their reversed boundaries have the same product, for `SU(2)`. -/
theorem prod_loop_map_invRev {α β : Type*} (u : α → SU 2) (b : Face3 → List (α × Bool))
    (G : List (Face3 × Bool × (β × Bool))) :
    (((G.map fun p ↦ (if p.2.1 then FreeGroup.invRev (b p.1) else b p.1, p.2.2)).map
      fun p ↦ loop u p.1).prod) = ((G.map Prod.fst).map fun f ↦ loop u (b f)).prod := by
  rw [List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ ↦ ?_)
  simp only [Function.comp_apply]
  split_ifs
  · exact loop_invRev _ _
  · rfl

/-- The average of the product of the traces around the faces of the three cubes. -/
theorem integral_cubes (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∫ W, (cubes.map fun f ↦
        loop (W ∘ Sum.map (link3 hd L) (link3 hd L)) (boundary3 f)).prod
          ∂linkMeasure 2 (Link d L ⊕ Link d L) = -((2 : ℂ) ^ 17)⁻¹ := by
  have key := integral_glue_eq (E := Link d L ⊕ Link d L) (N := 2) le_rfl
    ((link3_injective hd hL).sumMap (link3_injective hd hL)) (.inr (10, 1))
    (c := [(.inl (10, 1), false)]) (by decide) _ _ glues_cubes
  rw [List.length_map, show gluing3.length = 17 by decide +kernel] at key
  rw [← inv_pow]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)) key
  have h := prod_loop_map_invRev (W ∘ Sum.map (link3 hd L) (link3 hd L)) boundary3 gluing3
  simp only [cubes, List.map_cons, List.prod_cons, Nat.sub_self, pow_zero, mul_one, h]

/-- **A negative term in three dimensions.** On a periodic lattice of dimension at least three and
extent at least three, the term of the three cubes with the sign representation at every link is
`-2^{-17}` for `SU(2)`. This contradicts `W({n_p, n̄_p}, {λ_ℓ}) ≥ 0` in arXiv:1811.02817, equation
`final_form`. -/
theorem resolvedWeight_cubes (hd : 3 ≤ d) (hL : 3 ≤ L) :
    resolvedWeight 2 (cubesOccupation hd L) (cubesOccupationBar hd L) (signLabels _ _) =
      -((2 : ℂ) ^ 17)⁻¹ := by
  let P (W : Link d L ⊕ Link d L → SU 2) : ℂ :=
    (cubes.map fun f ↦ loop (W ∘ Sum.map (link3 hd L) (link3 hd L)) (boundary3 f)).prod
  have hP : Continuous P :=
    continuous_list_prod _ fun f _ ↦ (continuous_loop (boundary3 f)).comp
      (continuous_pi fun a ↦ continuous_apply (Sum.map (link3 hd L) (link3 hd L) a))
  have h1 : resolvedWeight 2 (cubesOccupation hd L) (cubesOccupationBar hd L) (signLabels _ _) =
      ∫ U, ∫ V, P (Sum.elim U V) ∂linkMeasure 2 (Link d L) ∂linkMeasure 2 (Link d L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U ↦ resolvedIntegrand_cubes hd hL U)
  rw [h1, integral_integral_link hP]
  exact integral_cubes hd hL

omit [NeZero L] in
/-- Every occupation number of the example is `0` or `1`. -/
theorem cubesOccupation_le (hd : 3 ≤ d) (hL : 3 ≤ L) (p : Plaquette d L) :
    cubesOccupation hd L p ≤ 1 ∧ cubesOccupationBar hd L p ≤ 1 := by
  have hinj : (fun f : Face3 ↦ (plaquette3 hd L f.1, f.2)).Injective := by
    rintro ⟨⟨v, ⟨⟨i, j⟩, hij⟩⟩, b⟩ ⟨⟨w, ⟨⟨k, l⟩, hkl⟩⟩, b'⟩ h
    obtain ⟨h0, h9⟩ := Prod.ext_iff.mp h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h0
    obtain ⟨h4, h5⟩ := Prod.ext_iff.mp (congrArg Subtype.val h2)
    have h6 : i = k := Fin.castLE_injective hd h4
    have h7 : j = l := Fin.castLE_injective hd h5
    have h8 : v = w := site3_injective hd hL h1
    have h10 : b = b' := h9
    subst h6 h7 h8 h10
    rfl
  have h : (cubesIn hd L).Nodup := (List.Nodup.of_map _ nodup_cubes).map hinj
  exact ⟨List.nodup_iff_count_le_one.mp h _, List.nodup_iff_count_le_one.mp h _⟩

/-- **The inequality `final_form` fails in three dimensions**, for `SU(2)` and occupation numbers
`0` and `1`. -/
theorem exists_resolvedWeight_neg_three (hd : 3 ≤ d) (hL : 3 ≤ L) :
    ∃ (n nbar : Plaquette d L → ℕ) (r : Labels n nbar), (∀ p, n p ≤ 1 ∧ nbar p ≤ 1) ∧
      resolvedWeight 2 n nbar r = -((2 : ℂ) ^ 17)⁻¹ :=
  ⟨_, _, _, cubesOccupation_le hd hL, resolvedWeight_cubes hd hL⟩

end Lattice

end LGT.DualWeights
