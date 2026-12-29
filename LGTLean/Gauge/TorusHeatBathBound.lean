/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarHeatBathBound
import LGTLean.Gauge.TorusHeatBathGap

/-!
# A volume-independent Arrhenius bound for heat baths on a two-dimensional torus

For compact second countable Hausdorff groups and strictly positive continuous class
functions of ratio at most `r`, the inverse heat-bath gap on **every** rectangular torus
with sides at least two is at most `64 r⁴`.

Keep the dual path of the cut-open rectangle and one link in each seam. Remove one face,
common to these two links. Each seam link then belongs to just one remaining factor.
Doubling the path indices makes room for these links in the chain estimate. Restoring
the missing factor costs one power of `r`. Gauge transformations then fill in all the
other links at no further cost.
-/

noncomputable section

open MeasureTheory Finset

namespace LGT.PlaquetteBounds

open HeatBath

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

private abbrev chart (v : ZMod M × ZMod N) :
    PlanarChart (hw.torus M N).val (fun g ↦ w g⁻¹) M N :=
  torusChart hw.central v

omit [NeZero M] in
private theorem cast_end {i : ℕ} (hi : i ≤ M) (h : (i : ZMod M) = 0) : i = 0 ∨ i = M := by
  rcases Nat.eq_zero_or_pos i with h₀ | hp
  · exact .inl h₀
  · exact .inr (le_antisymm hi (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff i M).mp h)))

private theorem seam_incident (b : ℕ × ℕ)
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

private def seed (M N : ℕ) [NeZero M] [NeZero N] : Finset ((ZMod M × ZMod N) × Bool) :=
  (hw.chart (0 : ZMod M × ZMod N)).dualPath 0 M 0 N ∪ {(0, false), (0, true)}

private theorem seed_order (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ∃ (u : (ZMod M × ZMod N) × Bool → ℕ) (q : ℕ × ℕ → ℕ),
      Set.InjOn u ↑(hw.seed M N) ∧ Set.InjOn q ↑((range M ×ˢ range N).erase (0, 0)) ∧
      ∀ b ∈ (range M ×ˢ range N).erase (0, 0), ∀ e ∈ hw.seed M N,
        e ∈ (hw.chart (0 : ZMod M × ZMod N)).face b →
        2 * q b ≤ u e ∧ u e ≤ 2 * q b + 2 := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  obtain ⟨p, q, hp, hq, hinc⟩ := C.dualPath_order le_rfl le_rfl 0 0
  rw [← range_eq_Ico, ← range_eq_Ico] at hq hinc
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
  refine ⟨u, q, hu, hq.mono (coe_subset.mpr (erase_subset _ _)), ?_⟩
  intro b hb e he hf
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

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]

private theorem poincare_seed (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (hw.torus M N).Poincare (fun _ ↦ ν) (hw.seed M N) (64 * r ^ 4) := by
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
  have hU : U.Poincare (fun _ ↦ ν) (hw.seed M N) (64 * r ^ 3) := by
    obtain ⟨u, q, hu, hq, hinc⟩ := hw.seed_order hM hN
    intro f
    have h := U.energy_le_of_intervals (fun _ ↦ ν) _ u hu hw.one_le (d := 2) (by decide)
      I q hq (u := 1) (fun _ ↦ one_pos) (Off.one _) (φ := C.factor hw.inv)
      (one_mul _).symm (a := fun _ ↦ a) (fun _ _ ↦ hw.lower_pos)
      (fun _ _ _ ↦ hw.inv.bounds _) ?_ f
    · norm_num at h
      exact h
    · intro b hb
      apply C.off_factor
      refine disjoint_left.mpr fun e he hf ↦ ?_
      obtain ⟨he, hbad⟩ := mem_filter.mp he
      have := hinc b hb e he hf
      omega
  have hr := zero_le_one.trans hw.one_le
  have ha := hw.lower_pos
  rw [show 64 * r ^ 4 = r * a * a⁻¹ * (64 * r ^ 3) by field_simp]
  apply hU.compare (by positivity) (by positivity)
  · intro x
    rw [hW]
    exact mul_le_mul_of_nonneg_right (hw.inv.bounds _).2 (U.pos x).le
  · intro x
    rw [hW, le_inv_mul_iff₀ ha]
    exact mul_le_mul_of_nonneg_right (hw.inv.bounds _).1 (U.pos x).le

variable [ν.IsHaarMeasure]

/-- **Uniform heat-bath Poincaré inequality on a torus.** Each link is updated at rate
one. The same constant works for every torus with both sides at least two and for every
compact second countable Hausdorff gauge group. -/
theorem poincare_torus (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (hw.torus M N).Poincare (fun _ ↦ ν) univ (64 * r ^ 4) := by
  let C := hw.chart (0 : ZMod M × ZMod N)
  have hK : r ^ 3 ≤ 64 * r ^ 4 := by
    have hr := hw.one_le
    exact (pow_le_pow_right₀ hr (by decide : 3 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hp := C.poincare_extend_dualPath ν hw.inv (i₀ := 0) (j₀ := 0)
    (A := {(0, false), (0, true)}) le_rfl le_rfl hK (hw.poincare_seed ν hM hN)
  refine hp.extend (subset_univ _) ?_
  intro S hS _ hs hmax
  obtain ⟨hint, hseam⟩ := union_subset_iff.mp hS
  have hh (x : ZMod M) (y : ZMod N) (hy : y ≠ 0) : ((x, y), false) ∈ S :=
    hint ((horizontal_mem_torusChart_region hw.central 0 _).mpr hy)
  have hv (x : ZMod M) (y : ZMod N) (hx : x ≠ 0) : ((x, y), true) ∈ S :=
    hint ((vertical_mem_torusChart_region hw.central 0 _).mpr hx)
  have add (x : ZMod M) (y : ZMod N) (e : (ZMod M × ZMod N) × Bool)
      (he : e ∈ ({((x, y), false), ((x, y), true)} : Finset _))
      (h₁ : ((x, y), false) ∈ insert e S) (h₂ : ((x, y), true) ∈ insert e S)
      (h₃ : ((x - 1, y), false) ∈ S) (h₄ : ((x, y - 1), true) ∈ S) : e ∈ S := by
    let D := hw.chart (x - 1, y - 1)
    have hstar : D.vertexStar 0 0 = {((x, y), false), ((x, y), true)} ∪
        {((x - 1, y), false), ((x, y - 1), true)} := by
      rw [D.vertexStar_eq]
      simp [D, torusChart]
    apply hmax e (mem_univ _)
    apply D.poincare_insert_of_vertexStar hw.inv ν (i := 0) (j := 0) hM hN _ _ hK hs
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

end LGT.PlaquetteBounds
