/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Gauge.PlanarHeatBathGap
import LGTLean.Net.HeatBathL2

/-!
# A volume-independent Arrhenius bound for heat baths on a two-dimensional torus

For compact second countable Hausdorff groups and strictly positive continuous class
functions of ratio at most `r`, the inverse heat-bath gap on **every** rectangular torus
with sides at least two is at most `64 r³`.

Keep the dual path of the cut-open rectangle and one link in each seam. Remove one face,
common to these two links. Each seam link then belongs to just one remaining factor.
Doubling the path indices makes room for these links in the chain estimate. Restoring
the missing factor costs one power of `r`. Gauge transformations then fill in all the
other links at no further cost.

For finite groups the matrix heat-bath Hamiltonian has simple ground state `√W` at
energy zero. The proof applies at every coupling, including for the Wilson plaquette
weight `exp(β Re tr ρ)`. See `docs/mass_gap.md`, section 2.
-/

noncomputable section

open MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT

open HeatBath

section Torus

variable {G : Type*} [Group G] {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- The Wilson weight on the `L₁ × L₂` torus: the product of `w(U_p)` over the plaquettes. -/
noncomputable def torusWeight (w : G → ℝ) (ω : (ZMod L₁ × ZMod L₂) × Bool → G) : ℝ :=
  ∏ v : ZMod L₁ × ZMod L₂, w ((rectangularPlaquette v).holonomy ω)

private theorem natCast_injOn {L i j : ℕ} (hi : i < L) (hj : j < L) (h : (i : ZMod L) = j) :
    i = j := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

private theorem natCast_injOn' {L i j : ℕ} (hi : i ≤ L) (hj₀ : 0 < j) (hj : j < L)
    (h : (i : ZMod L) = j) : i = j := by
  rcases hi.lt_or_eq with hi | rfl
  · exact natCast_injOn hi hj h
  · rw [ZMod.natCast_self, ← Nat.cast_zero] at h
    exact absurd (natCast_injOn (hj₀.trans hj) hj h) hj₀.ne

/-- **The torus cut open along the row and the column through `v₀`** is a planar chart of size
`L₁ × L₂`. The holonomies of the chart are the inverses of those of the plaquettes, up to
conjugation. -/
noncomputable def torusChart {w : G → ℝ} (hclass : ∀ g h, w (h * g * h⁻¹) = w g)
    (v₀ : ZMod L₁ × ZMod L₂) :
    PlanarChart (torusWeight (L₁ := L₁) (L₂ := L₂) w) (fun g ↦ w g⁻¹) L₁ L₂ where
  h i j := ((v₀.1 + i, v₀.2 + j), false)
  v i j := ((v₀.1 + i, v₀.2 + j), true)
  rest _ := 1
  h_inj hi hj hi' hj₀ hj' h := by
    simp only [Prod.mk.injEq, add_right_inj, and_true] at h
    exact ⟨natCast_injOn hi hi' h.1, natCast_injOn' hj hj₀ hj' h.2⟩
  v_inj hi hj hi₀ hi' hj' h := by
    simp only [Prod.mk.injEq, add_right_inj, and_true] at h
    exact ⟨natCast_injOn' hi hi₀ hi' h.1, natCast_injOn hj hj' h.2⟩
  h_ne_v := by simp
  v_ne_h := by simp
  rest_pos _ := one_pos
  rest_congr _ _ _ := rfl
  weight_eq ω := by
    rw [one_mul, torusWeight]
    symm
    refine prod_nbij (fun p ↦ (v₀.1 + p.1, v₀.2 + p.2)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at hij hij'
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext (natCast_injOn hij.1 hij'.1 h.1) (natCast_injOn hij.2 hij'.2 h.2)
    · rintro ⟨a, b⟩ -
      refine ⟨((a - v₀.1).val, (b - v₀.2).val), ?_, ?_⟩
      · simp [ZMod.val_lt]
      · simp
    · rintro ⟨i, j⟩ -
      rw [← hclass _ (ω ((v₀.1 + i, v₀.2 + j), false))]
      simp only [planarHolonomy, rectangularPlaquette, Lattice.Path.holonomy, Nat.cast_add,
        Nat.cast_one, add_assoc, mul_one]
      congr 1
      group

variable {w : G → ℝ} (hclass : ∀ g h, w (h * g * h⁻¹) = w g)

theorem horizontal_mem_torusChart_region (v₀ v : ZMod L₁ × ZMod L₂) :
    (v, false) ∈ (torusChart hclass v₀).region 0 L₁ 0 L₂ ↔ v.2 ≠ v₀.2 := by
  have hv : (v, false) = (torusChart hclass v₀).h (v.1 - v₀.1).val (v.2 - v₀.2).val := by
    simp [torusChart]
  rw [hv, PlanarChart.h_mem_region _ le_rfl le_rfl (ZMod.val_lt _) (ZMod.val_lt _).le]
  have h₁ := ZMod.val_lt (v.1 - v₀.1)
  have h₂ := ZMod.val_lt (v.2 - v₀.2)
  rw [← sub_ne_zero, ← (ZMod.val_ne_zero (v.2 - v₀.2))]
  omega

theorem vertical_mem_torusChart_region (v₀ v : ZMod L₁ × ZMod L₂) :
    (v, true) ∈ (torusChart hclass v₀).region 0 L₁ 0 L₂ ↔ v.1 ≠ v₀.1 := by
  have hv : (v, true) = (torusChart hclass v₀).v (v.1 - v₀.1).val (v.2 - v₀.2).val := by
    simp [torusChart]
  rw [hv, PlanarChart.v_mem_region _ le_rfl le_rfl (ZMod.val_lt _).le (ZMod.val_lt _)]
  have h₁ := ZMod.val_lt (v.1 - v₀.1)
  have h₂ := ZMod.val_lt (v.2 - v₀.2)
  rw [← sub_ne_zero, ← (ZMod.val_ne_zero (v.1 - v₀.1))]
  omega

end Torus

namespace PlaquetteBounds

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {w : G → ℝ} {a r : ℝ} (hw : PlaquetteBounds w a r)
  {M N : ℕ} [NeZero M] [NeZero N]

/-- The usual torus weight, bundled with its positivity and continuity. -/
def torus (M N : ℕ) [NeZero M] [NeZero N] : Weight ((ZMod M × ZMod N) × Bool) G where
  val := ⟨torusWeight w, by
    unfold torusWeight
    apply continuous_finsetProd
    intro v _
    exact hw.continuous.comp (by simp only [rectangularPlaquette, Lattice.Path.holonomy]; fun_prop)⟩
  pos _ := prod_pos fun _ _ ↦ hw.pos _

/-- Planar chart for the torus, with its origin translated to `v`. -/
abbrev chart (v : ZMod M × ZMod N) :
    PlanarChart (hw.torus M N).val (fun g ↦ w g⁻¹) M N :=
  torusChart hw.central v

omit [NeZero M] in
private theorem cast_end {i : ℕ} (hi : i ≤ M) (h : (i : ZMod M) = 0) : i = 0 ∨ i = M := by
  rcases Nat.eq_zero_or_pos i with h₀ | hp
  · exact .inl h₀
  · exact .inr (le_antisymm hi (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff i M).mp h)))

/-- The two seam links each meet just one face other than the origin. -/
theorem seam_incident (b : ℕ × ℕ)
    (hb : b ∈ (range M ×ˢ range N).erase (0, 0)) :
    ((0, false) ∈ (hw.chart (0 : ZMod M × ZMod N)).face b → b = (0, N - 1)) ∧
    ((0, true) ∈ (hw.chart (0 : ZMod M × ZMod N)).face b → b = (M - 1, 0)) := by
  obtain ⟨i, j⟩ := b
  simp only [mem_erase, mem_product, mem_range, ne_eq, Prod.mk.injEq] at hb
  have hi := hb.2.1
  have hj := hb.2.2
  simp only [PlanarChart.face, chart, torusChart, Prod.fst_zero, Prod.snd_zero, zero_add,
    mem_insert, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, false_or, or_false]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · have := cast_end hi.le h.symm
      have := cast_end hj.le h'.symm
      omega
    · have := cast_end hi.le h.symm
      have := cast_end hj h'.symm
      omega
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · have := cast_end hi.le h.symm
      have := cast_end hj.le h'.symm
      omega
    · have := cast_end hi h.symm
      have := cast_end hj.le h'.symm
      omega

private theorem insert_order {E : Type*} [DecidableEq E] {T : Finset E} {x y : E}
    {p : E → ℕ} (hp : Set.InjOn p ↑T) (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y)
    {m n : ℕ} (hmn : m ≠ n) :
    ∃ u : E → ℕ, Set.InjOn u ↑(T ∪ {x, y}) ∧ (∀ e ∈ T, u e = 2 * p e) ∧
      u x = 2 * m + 1 ∧ u y = 2 * n + 1 := by
  let u (e : E) := if e = x then 2 * m + 1 else if e = y then 2 * n + 1 else 2 * p e
  have h (e : E) (he : e ∈ T) : u e = 2 * p e := by
    simp [u, show e ≠ x from fun h ↦ hx (h ▸ he), show e ≠ y from fun h ↦ hy (h ▸ he)]
  have h₁ : u x = 2 * m + 1 := by simp [u]
  have h₂ : u y = 2 * n + 1 := by simp [u, hxy.symm]
  refine ⟨u, ?_, h, h₁, h₂⟩
  rw [union_comm, insert_union, singleton_union, coe_insert, coe_insert,
    Set.injOn_insert (by simp [hx, hxy]), Set.injOn_insert (by simpa using hy)]
  refine ⟨⟨fun e he f hf hef ↦ hp he hf ?_, ?_⟩, ?_⟩
  · rw [h e he, h f hf] at hef
    omega
  · rintro ⟨e, he, heq⟩
    rw [h e he, h₂] at heq
    omega
  · rintro ⟨e, he, heq⟩
    rcases Set.mem_insert_iff.mp he with rfl | he
    · omega
    · rw [h e he] at heq
      omega

/-- The dual path completed with one seam link in each direction. -/
def seed (M N : ℕ) [NeZero M] [NeZero N] : Finset ((ZMod M × ZMod N) × Bool) :=
  (hw.chart (0 : ZMod M × ZMod N)).dualPath 0 M 0 N ∪ {(0, false), (0, true)}

private theorem seed_order (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ∃ (u : (ZMod M × ZMod N) × Bool → ℕ) (q : ℕ × ℕ → ℕ),
      Set.InjOn u ↑(hw.seed M N) ∧ Set.InjOn q ↑((range M ×ˢ range N).erase (0, 0)) ∧
      (∀ b ∈ (range M ×ˢ range N).erase (0, 0), ∀ e ∈ hw.seed M N,
        e ∈ (hw.chart (0 : ZMod M × ZMod N)).face b →
        2 * q b ≤ u e ∧ u e ≤ 2 * q b + 2) ∧
      ∀ b ∈ (range M ×ˢ range N).erase (0, 0), 2 * q b + 2 ≤ (hw.seed M N).sup u →
        ∃ e ∈ hw.seed M N, u e = 2 * q b + 2 ∧
          e ∈ (hw.chart (0 : ZMod M × ZMod N)).region 0 M 0 N ∧
          e ∈ (hw.chart (0 : ZMod M × ZMod N)).face b := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  obtain ⟨p, q, -, -, hp, hq, hinc, hnext⟩ := C.dualPath_order le_rfl le_rfl 0 0
  rw [← range_eq_Ico, ← range_eq_Ico] at hq hinc hnext
  have hT := C.dualPath_subset_region (i₀ := 0) (j₀ := 0) le_rfl le_rfl
  have hx : (0, false) ∉ C.dualPath 0 M 0 N := fun he ↦
    (horizontal_mem_torusChart_region hw.central 0 0).mp (hT he) rfl
  have hy : (0, true) ∉ C.dualPath 0 M 0 N := fun he ↦
    (vertical_mem_torusChart_region hw.central 0 0).mp (hT he) rfl
  have hne : q (0, N - 1) ≠ q (M - 1, 0) := by
    intro h
    have he := hq (show (0, N - 1) ∈ range M ×ˢ range N by simp; omega)
      (show (M - 1, 0) ∈ range M ×ˢ range N by simp; omega) h
    simp only [Prod.mk.injEq] at he
    omega
  obtain ⟨u, hu, hut, hux, huy⟩ := insert_order hp hx hy (by simp) hne
  refine ⟨u, q, hu, hq.mono (coe_subset.mpr (erase_subset _ _)), ?_, ?_⟩
  · intro b hb e he hf
    rcases mem_union.mp he with ht | h
    · have h := hinc b (mem_of_mem_erase hb) e ht hf
      rw [hut _ ht]
      omega
    · have hseam := hw.seam_incident b hb
      rcases mem_insert.mp h with rfl | h
      · rw [hseam.1 hf, hux]
        omega
      · obtain rfl := mem_singleton.mp h
        rw [hseam.2 hf, huy]
        omega
  · intro b hb h
    obtain ⟨e, he, hlt⟩ := Finset.lt_sup_iff.mp (show 2 * q b + 1 < (hw.seed M N).sup u from h)
    obtain ⟨f, hf, heq, hface⟩ := hnext b (mem_of_mem_erase hb) (by
      rw [lt_max_iff, Finset.lt_sup_iff, Finset.lt_sup_iff]
      rcases mem_union.mp he with ht | h'
      · rw [hut _ ht] at hlt
        exact Or.inl ⟨e, ht, by omega⟩
      · right
        rcases mem_insert.mp h' with rfl | h'
        · rw [hux] at hlt
          exact ⟨(0, N - 1), by simp; omega, by omega⟩
        · obtain rfl := mem_singleton.mp h'
          rw [huy] at hlt
          exact ⟨(M - 1, 0), by simp; omega, by omega⟩)
    exact ⟨f, mem_union_left _ hf, by rw [hut _ hf, heq]; omega, hT hf, hface⟩

/-! ### Completing the seed by periodic gauge stars -/

private def star (v : ZMod M × ZMod N) :=
  (hw.chart (v.1 - 1, v.2 - 1)).vertexStar 0 0

private theorem star_eq (x : ZMod M) (y : ZMod N) :
    hw.star (x, y) = {((x, y), false), ((x, y), true)} ∪
        {((x - 1, y), false), ((x, y - 1), true)} := by
  rw [star, (hw.chart _).vertexStar_eq]
  simp [torusChart]

private theorem card_stars_le_two (e : (ZMod M × ZMod N) × Bool) :
    #{v : ZMod M × ZMod N | e ∈ hw.star v} ≤ 2 := by
  have hc (p q : ZMod M × ZMod N) : #({p, q} : Finset _) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  rcases e with ⟨⟨x, y⟩, _ | _⟩
  · refine (card_le_card ?_).trans (hc (x, y) (x + 1, y))
    rintro ⟨s, t⟩ h
    simp only [mem_filter, mem_univ, true_and, star_eq, mem_union, mem_insert, mem_singleton,
      Prod.mk.injEq, Bool.false_eq_true, and_true, and_false, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨h, rfl⟩
    · simp
    · simp [h]
  · refine (card_le_card ?_).trans (hc (x, y) (x, y + 1))
    rintro ⟨s, t⟩ h
    simp only [mem_filter, mem_univ, true_and, star_eq, mem_union, mem_insert, mem_singleton,
      Prod.mk.injEq, Bool.true_eq_false, and_true, and_false, false_or] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
    · simp
    · simp [h]

private theorem seed_closure {S : Finset ((ZMod M × ZMod N) × Bool)}
    (hS : hw.seed M N ⊆ S) (hclose : ∀ v, ∀ e ∈ hw.star v, hw.star v ⊆ insert e S → e ∈ S) :
    univ ⊆ S := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  obtain ⟨hp, hseam⟩ := union_subset_iff.mp hS
  have hint : C.region 0 M 0 N ⊆ S := by
    apply C.region_subset_of_dualPath hp
    intro i j _ _ _ _
    have he : hw.star ((i : ZMod M) + 1, (j : ZMod N) + 1) = C.vertexStar i j := by
      rw [star_eq, C.vertexStar_eq]
      simp [C, torusChart]
    rw [← he]
    exact hclose _
  have hh (x : ZMod M) (y : ZMod N) (hy : y ≠ 0) : ((x, y), false) ∈ S :=
    hint ((horizontal_mem_torusChart_region hw.central 0 _).mpr hy)
  have hv (x : ZMod M) (y : ZMod N) (hx : x ≠ 0) : ((x, y), true) ∈ S :=
    hint ((vertical_mem_torusChart_region hw.central 0 _).mpr hx)
  have add (x : ZMod M) (y : ZMod N) (e : (ZMod M × ZMod N) × Bool)
      (he : e ∈ ({((x, y), false), ((x, y), true)} : Finset _))
      (h₁ : ((x, y), false) ∈ insert e S) (h₂ : ((x, y), true) ∈ insert e S)
      (h₃ : ((x - 1, y), false) ∈ S) (h₄ : ((x, y - 1), true) ∈ S) : e ∈ S := by
    have hstar := hw.star_eq x y
    apply hclose (x, y) e
    · rw [hstar]
      exact mem_union_left _ he
    · rw [hstar, union_subset_iff, insert_subset_iff, insert_subset_iff, singleton_subset_iff,
        singleton_subset_iff]
      exact ⟨⟨h₁, h₂⟩, mem_insert_of_mem h₃, mem_insert_of_mem h₄⟩
  have row (i : ℕ) (hi : i < M) : (((i : ZMod M), 0), false) ∈ S := by
    induction i with
    | zero => simpa using! hseam (mem_insert_self _ _)
    | succ i ih =>
      have hx : ((i + 1 : ℕ) : ZMod M) ≠ 0 := fun h ↦ by
        have := cast_end hi.le h
        omega
      exact add _ _ _ (mem_insert_self _ _) (mem_insert_self _ _)
        (mem_insert_of_mem (hv _ _ hx)) (by simpa using ih (by omega)) (hv _ _ hx)
  have col (j : ℕ) (hj : j < N) : ((0, (j : ZMod N)), true) ∈ S := by
    induction j with
    | zero => simpa using! hseam (mem_insert_of_mem (mem_singleton_self _))
    | succ j ih =>
      have hy : ((j + 1 : ℕ) : ZMod N) ≠ 0 := fun h ↦ by
        have := cast_end hj.le h
        omega
      exact add _ _ _ (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (hh _ _ hy))
        (mem_insert_self _ _) (hh _ _ hy) (by simpa using ih (by omega))
  rintro ⟨⟨x, y⟩, _ | _⟩ _
  · by_cases hy : y = 0
    · simpa [hy] using row x.val x.val_lt
    · exact hh _ _ hy
  · by_cases hx : x = 0
    · simpa [hx] using col y.val y.val_lt
    · exact hv _ _ hx

/-- A torus link is interior to a translated chart, so its conditional weight
varies by at most `r²`, including when a side has length two. -/
theorem cut_singleton_torus (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) : (hw.torus M N).Cut {e} {e} (r ^ 2) := by
  rcases e with ⟨⟨x, y⟩, b⟩
  let C := hw.chart (x - 1, y - 1)
  have he : ((x, y), b) ∈ C.vertexStar 0 0 := by
    change ((x, y), b) ∈ hw.star (x, y)
    cases b <;> simp [star_eq]
  exact C.cut_singleton hw.inv le_rfl le_rfl (C.vertexStar_subset_region
    (i := 0) (j := 0) hM hN le_rfl le_rfl (Nat.zero_le _) hM (Nat.zero_le _) hN he)

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

private theorem seed_estimates (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (hw.torus M N).Poincare (fun _ ↦ ν) (hw.seed M N) (64 * r ^ 3) ∧
    (hw.torus M N).Tensorizes (fun _ ↦ ν) (hw.seed M N)
      (30720 * r ^ 3 * (1 + Real.log r) ^ 2) := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  let I := (range M ×ˢ range N).erase (0, 0)
  let U : Weight ((ZMod M × ZMod N) × Bool) G :=
    ⟨∏ b ∈ I, C.factor hw.inv b, fun x ↦ by
      rw [prod_apply]
      exact prod_pos fun _ _ ↦ hw.pos _⟩
  have hW (x) : (hw.torus M N).val x = C.factor hw.inv (0, 0) x * U.val x := by
    rw [C.weight_eq]
    have hr : C.rest x = 1 := rfl
    rw [hr, one_mul]
    change _ = _ * (∏ b ∈ I, C.factor hw.inv b) x
    rw [prod_apply]
    exact (mul_prod_erase (range M ×ˢ range N) (fun b ↦ C.factor hw.inv b x)
      (a := (0, 0)) (by simp; omega)).symm
  obtain ⟨u, q, hu, hq, hinc, hnext⟩ := hw.seed_order hM hN
  let A := hw.seed M N
  have hs : ∀ b ∈ I, Off (A.filter fun e ↦ u e < 2 * q b ∨ 2 * q b + 2 < u e)
      (C.factor hw.inv b) := by
    intro b hb
    apply C.off_factor
    refine disjoint_left.mpr fun e he hf ↦ ?_
    obtain ⟨he, hbad⟩ := mem_filter.mp he
    have := hinc b hb e he hf
    omega
  have hbal : ∀ b ∈ I, 2 * q b + 2 ≤ A.sup u →
      ∃ e ∈ A, u e = 2 * q b + 2 ∧ Off A (resample (fun _ ↦ ν) {e} (C.factor hw.inv b)) := by
    rintro ⟨k, l⟩ hb h
    obtain ⟨e, he, heq, hreg, hf⟩ := hnext _ hb h
    simp only [I, mem_erase, mem_product, mem_range] at hb
    exact ⟨e, he, heq, C.off_resample_factor hw.inv ν le_rfl le_rfl hb.2.1 hb.2.2 hreg hf⟩
  have hr := zero_le_one.trans hw.one_le
  constructor
  · rw [show 64 * r ^ 3 = r * (64 * r ^ 2) by ring]
    refine Weight.Poincare.mul_factor (U := U) ?_ (by positivity) hw.lower_pos hr
      (φ := C.factor hw.inv (0, 0)) (fun _ ↦ hw.inv.bounds _) hW
    intro f
    have h := U.energy_le_of_balanced_intervals (fun _ ↦ ν) _ u hu hw.one_le (d := 2) (by decide)
      I q hq (u := 1) (fun _ ↦ one_pos) (Off.one _) (φ := C.factor hw.inv)
      (one_mul _).symm (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos)
      (fun _ _ _ ↦ hw.inv.bounds _) hs hbal f
    norm_num at h
    exact h
  · rw [show 30720 * r ^ 3 * (1 + Real.log r) ^ 2 =
      r * (15360 * (2 : ℕ) * r ^ 2 * (1 + Real.log r) ^ 2) by push_cast; ring]
    refine Weight.Tensorizes.mul_factor (U := U) ?_ (by positivity) hw.lower_pos hr
      (φ := C.factor hw.inv (0, 0)) (fun _ ↦ hw.inv.bounds _) hW
    exact U.tensorizes_of_balanced_intervals (fun _ ↦ ν) _ u hu hw.one_le (d := 2) (by decide)
      I q hq (u := 1) (fun _ ↦ one_pos) (Off.one _) (φ := C.factor hw.inv)
      (one_mul _).symm (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos)
      (fun _ _ _ ↦ hw.inv.bounds _) hs hbal

omit [ν.IsHaarMeasure] in
/-- Fill the torus from a bound on the dual path and the two seam links.
Any rule for extending the bound across a single gauge star suffices. -/
theorem poincare_torus_of_seed {K : ℝ}
    (hp : (hw.torus M N).Poincare (fun _ ↦ ν) (hw.seed M N) K)
    (hstar : ∀ (v : ZMod M × ZMod N) (S : Finset ((ZMod M × ZMod N) × Bool)) e,
      e ∈ (hw.chart v).vertexStar 0 0 → (hw.chart v).vertexStar 0 0 ⊆ insert e S →
      (hw.torus M N).Poincare (fun _ ↦ ν) S K →
      (hw.torus M N).Poincare (fun _ ↦ ν) (insert e S) K) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ K := by
  refine Weight.extend_by_insert
    (P := fun S ↦ (hw.torus M N).Poincare (fun _ ↦ ν) S K) hp (subset_univ _) ?_
  intro S hS _ hs hmax
  refine hw.seed_closure hS ?_
  intro v e he hm
  exact hmax e (mem_univ _) (hstar (v.1 - 1, v.2 - 1) S e he hm hs)

/-- **Uniform heat-bath Poincaré inequality on a torus.** Each link is updated at rate
one. The same constant works for every torus with both sides at least two and for every
compact second countable Hausdorff gauge group. -/
theorem poincare_torus (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ (64 * r ^ 3) := by
  have hK : 16 * r ^ 2 ≤ 64 * r ^ 3 :=
    mul_le_mul (by norm_num) (pow_le_pow_right₀ hw.one_le (by decide : 2 ≤ 3))
      (sq_nonneg _) (by norm_num)
  refine hw.poincare_torus_of_seed ν (hw.seed_estimates ν hM hN).1 ?_
  intro v S e he hm hs
  exact (hw.chart v).poincare_insert_of_vertexStar hw.inv ν (i := 0) (j := 0)
    hM hN he hm hK hs

/-- **Uniform entropy tensorization on the torus.** For positive continuous densities
relative to the Gibbs weight, the constant is at most `33280 r³ (1 + log r)²`. -/
theorem tensorizes_torus (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (hw.torus M N).Tensorizes (fun _ ↦ ν) univ
      (33280 * r ^ 3 * (1 + Real.log r) ^ 2) := by
  have hr := hw.one_le
  have hl := Real.log_nonneg hr
  have h := (hw.seed_estimates ν hM hN).2
  refine (h.extend (by positivity) (subset_univ _) univ hw.star (fun _ _ ↦ subset_univ _)
    (K' := 1280 * r ^ 2 * (1 + 2 * Real.log r)) (by positivity)
    (fun v _ ↦ (hw.chart (v.1 - 1, v.2 - 1)).tensorizes_vertexStar hw.inv ν
      (i := 0) (j := 0) hM hN)
    (fun v _ _ he _ hm ↦ (hw.chart (v.1 - 1, v.2 - 1)).entropy_insert_of_vertexStar
      hw.inv ν (i := 0) (j := 0) hM hN he hm)
    (D := 2) (fun e _ ↦ hw.card_stars_le_two e)
    (fun _ hs hcl ↦ hw.seed_closure hs fun v ↦ hcl v (mem_univ _))).mono ?_
  push_cast
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 2 ≤ 3))
    (_root_.sq_nonneg (1 + Real.log r))
  nlinarith only [hy, _root_.sq_nonneg (r * Real.log r)]

/-- Transfer one-spin Haar variance bounds to the torus at cost `64 r⁵`. -/
theorem energy_torus_of_singleSite (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → G, ℝ)}
    {q : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → G, ℝ)}
    (hq : ∀ e, 0 ≤ q e)
    (hsite : ∀ e x, referenceVariance ν (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, q e (Function.update x e t) ∂ν) :
    (hw.torus M N).energy (fun _ ↦ ν) univ f ≤
      64 * r ^ 5 * ∑ e, (hw.torus M N).mass (fun _ ↦ ν) (q e) := by
  have := hw.one_le
  rw [show 64 * r ^ 5 = 64 * r ^ 3 * r ^ 2 by ring]
  exact (hw.poincare_torus ν hM hN).of_singleSite (by positivity) (sq_nonneg _)
    (fun e _ ↦ hw.cut_singleton_torus hM hN e) (fun e _ ↦ hq e) (fun e _ ↦ hsite e)

/-- Transfer one-spin Haar entropy inequalities to the full torus. In particular,
a one-spin gradient log-Sobolev bound transfers at cost `33280 r⁵ (1 + log r)²`.
The one-spin inequality for the chosen energy density is an explicit input. -/
theorem entropyOf_torus_of_singleSite (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → G, ℝ)} (hf : 0 ≤ f)
    {q : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → G, ℝ)}
    (hq : ∀ e, 0 ≤ q e)
    (hsite : ∀ e x, referenceEntropy ν (fun t ↦ f (Function.update x e t)) ≤
      ∫ t, q e (Function.update x e t) ∂ν) :
    (hw.torus M N).entropyOf (fun _ ↦ ν) univ f ≤
      33280 * r ^ 5 * (1 + Real.log r) ^ 2 *
        ∑ e, (hw.torus M N).mass (fun _ ↦ ν) (q e) := by
  have := hw.one_le
  rw [show 33280 * r ^ 5 * (1 + Real.log r) ^ 2 =
    33280 * r ^ 3 * (1 + Real.log r) ^ 2 * r ^ 2 by ring]
  exact (hw.tensorizes_torus ν hM hN).of_singleSite (by positivity) (sq_nonneg _)
    (fun e _ ↦ hw.cut_singleton_torus hM hN e) hf (fun e _ ↦ hq e) (fun e _ ↦ hsite e)

/-- The positive heat-bath generator on complex Gibbs `L²` on the torus has a simple
ground state at zero, and its entire remaining spectrum lies above `1/(64 r³)`. -/
theorem isGappedOperator_torus (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ManyBody.IsGappedOperator
      (((hw.torus M N).generatorL2 (fun _ ↦ ν)).toPMap ⊤) 0 (64 * r ^ 3)⁻¹ := by
  have := hw.one_le
  exact (hw.poincare_torus ν hM hN).isGappedOperator (by positivity)

end PlaquetteBounds

/-! ### The matrix gap for finite groups -/

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Explicit gap for the matrix heat bath on the torus.** A single ratio bound for the
weight of one plaquette works in every volume. -/
theorem hasHeatBathGap_torus_of_bounds {w : G → ℝ} {a r : ℝ} (ha : 0 < a)
    (hb : ∀ g, a ≤ w g ∧ w g ≤ r * a) (hclass : ∀ g h, w (h * g * h⁻¹) = w g)
    {M N : ℕ} [NeZero M] [NeZero N] (hM : 2 ≤ M) (hN : 2 ≤ N) :
    HasHeatBathGap (torusWeight (L₁ := M) (L₂ := N) w) univ (64 * r ^ 3)⁻¹ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨by simpa using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hw : PlaquetteBounds w a r := ⟨continuous_of_discreteTopology, hclass, ha, hb⟩
  have hr := hw.one_le
  exact (hw.poincare_torus ν hM hN).hasHeatBathGap (by positivity)

/-- **A gap at every coupling on the two-dimensional torus.** Let `G` be a finite gauge group,
abelian or not, and `w` a positive class function on `G`, for instance `w = exp(β Re χ)` with any
`β`. There is `γ > 0`, depending on `w` only, such that on the `L₁ × L₂` torus with the Wilson
weight `∏ p, w(U_p)`, for all `L₁, L₂ ≥ 2`, the heat-bath operator of all links has the gap `γ`:
```
γ (1 - P) ≤ ∑ e, (1 - P_{e}),
```
where `P` is the projection onto the square root of the weight. -/
theorem exists_forall_hasHeatBathGap_torus {w : G → ℝ} (hw : ∀ g, 0 < w g)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      HasHeatBathGap (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ γ := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨a, r, hb⟩ := PlaquetteBounds.exists_of_pos continuous_of_discreteTopology hw hclass
  have hr := hb.one_le
  exact ⟨(64 * r ^ 3)⁻¹, by positivity, fun _ _ _ _ hM hN ↦
    hasHeatBathGap_torus_of_bounds hb.lower_pos hb.bounds hclass hM hN⟩

/-- **A gapped heat-bath Hamiltonian at every coupling on the two-dimensional torus.** For every
positive class function `w` on the finite group `G` there is `γ > 0` such that on every torus with
`L₁, L₂ ≥ 2` the matrix `H = ∑ e, (1 - P_{e})` of the Wilson weight `W = ∏ p, w(U_p)` has the
eigenvalue zero, with the ground space spanned by `√W`, and all its other eigenvalues are at least
`γ`. -/
theorem exists_forall_isGapped_torus {w : G → ℝ} (hw : ∀ g, 0 < w g)
    (hclass : ∀ g h, w (h * g * h⁻¹) = w g) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      ManyBody.IsGapped (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ) 0 γ ∧
        ManyBody.groundSpace (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂) w) univ) 0 =
          Submodule.span ℂ {sqrtWeight (torusWeight w)} := by
  obtain ⟨γ, hγ, h⟩ := exists_forall_hasHeatBathGap_torus hw hclass
  refine ⟨γ, hγ, fun L₁ L₂ _ _ h₁ h₂ ↦ ?_⟩
  have hW : ∀ ω, 0 < torusWeight (L₁ := L₁) (L₂ := L₂) w ω := fun ω ↦ prod_pos fun _ _ ↦ hw _
  exact ⟨(h L₁ L₂ h₁ h₂).isGapped hW hγ, (h L₁ L₂ h₁ h₂).groundSpace_univ hW hγ⟩

/-- **The Wilson action.** The gap for the Boltzmann factor `exp(β Re tr ρ(U_p))` of a
representation `ρ` of a finite gauge group, for every real `β`. -/
theorem exists_forall_isGapped_torus_wilson {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℂ) (β : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂], 2 ≤ L₁ → 2 ≤ L₂ →
      ManyBody.IsGapped (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂)
        fun g ↦ Real.exp (β * (ρ g).trace.re)) univ) 0 γ ∧
        ManyBody.groundSpace (heatBathHamiltonian (torusWeight (L₁ := L₁) (L₂ := L₂)
          fun g ↦ Real.exp (β * (ρ g).trace.re)) univ) 0 =
          Submodule.span ℂ {sqrtWeight (torusWeight fun g ↦ Real.exp (β * (ρ g).trace.re))} := by
  refine exists_forall_isGapped_torus (fun g ↦ Real.exp_pos _) fun g h ↦ ?_
  have : (ρ (h * g * h⁻¹)).trace = (ρ g).trace := by
    rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [this]

end Torus

end LGT
