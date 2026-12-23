/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongCouplingUntruncated
import LGTLean.Gauge.ShortestPath

/-!
# The static potential is at most the electric energy of a flux tube

Let `E(q)` be the infimum of the spectrum of the Kogut–Susskind Hamiltonian of untruncated compact
QED on the fluxes of divergence `q`. For every integer flux `w`, on every finite lattice and at
every coupling `g`,

`E(div w) ≤ E(0) + (g²/2) Σ_e w_e²`.

So the static potential between charges `q` at `x` and `-q` at `y` is at most `(g²/2) q² n` when a
path of `n` links, none followed twice, joins `x` to `y`: the string tension is at most
its value `g²/2` at the order zero in the magnetic term. With the lower bound of
`LGTLean/Examples/StrongCouplingUntruncated.lean`, at strong coupling the static potential of unit
charges at the distance `n` lies between `(g²/2 - 2 e d / g²) n` and `(g²/2) n`.

*Proof.* Let `φ` be a unit wave function without charges and `W` the shift of the flux by `w`.
`W` commutes with the magnetic term, and the electric energy of `W φ` is that of `φ` plus
`(g²/2) (2 Σ_e w_e ⟨l_e⟩ + Σ_e w_e²)`. The charge conjugation `|l⟩ ↦ |-l⟩` commutes with the
Hamiltonian, preserves the sector without charges and changes the sign of `⟨l_e⟩`. So the
linear term is at most zero for `φ` or for its conjugate. The argument uses of the electric energy
`f` of a link only that `f(a + b) + f(-a + b) ≤ 2 f(a) + 2 h(b)`, where `h(b)` is the energy
charged for the flux `b`. It is stated for such an `f` and any abelian flux group, and gives for the
`ℤ_N` theory `E(div w) ≤ E(0) + λ Σ_e (1 - cos(2π w_e / N))`.

**Scope restriction (finite lattice, min–max values):** as in
`LGTLean/Examples/StrongCouplingUntruncated.lean`, the energies are min–max values over finitely
supported wave functions, on a finite lattice. See
`docs/paper-gaps/zcr16_strong_coupling_string_tension.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157: the flux tube between two
static charges and its energy `(g²/2) C₂ R` at the order zero in the magnetic term. The bound at
nonzero magnetic coupling is not a statement of the source.

## Main results

* `LGT.StrongCoupling.minMaxValue_divergence_le` — the bound for a general even electric energy.
* `LGT.StrongCoupling.minMaxValue_fluxSector_divergence_le`,
  `LGT.StrongCoupling.minMaxValue_pairCharge_le` — compact QED, at every coupling.
* `LGT.StrongCoupling.minMaxValue_pairCharge_hamiltonianZN_le` — the `ℤ_N` theory.
* `LGT.StrongCoupling.string_tension_bounds`, `LGT.StrongCoupling.hypercubic_string_tension` — the
  two-sided bounds at strong coupling.
-/

open LGT.Compression LGT.ZNLimit LGT.AbelianFlux Real
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace Compression

variable {X : Type*} [DecidableEq X] {T : Module.End ℂ (X →₀ ℂ)}

/-- **A trial state gives a Rayleigh bound at level zero.** -/
theorem mem_minMaxBounds_zero {S : Set X} {s : Finset X} (hs : ↑s ⊆ S) {x : EuclideanSpace ℂ s}
    (hx : x ≠ 0) {e : ℝ} (he : RCLike.re ⟪x, compress s T x⟫_ℂ ≤ e * ‖x‖ ^ 2) :
    e ∈ minMaxBounds T S 0 := by
  refine ⟨s, Submodule.span ℂ {x}, hs, finrank_span_singleton hx, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have h : ⟪c • x, compress s T (c • x)⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪x, compress s T x⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']
    push_cast
    rfl
  rw [h, RCLike.re_to_complex, Complex.re_ofReal_mul, norm_smul, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

/-- The Rayleigh bounds of a sector contained in a finite set are bounded below. -/
theorem bddBelow_minMaxBounds_of_subset {S : Set X} (t : Finset X) (hS : S ⊆ t) (k : ℕ) :
    BddBelow (minMaxBounds T S k) := by
  set A := LinearMap.toContinuousLinearMap (compress t T)
  refine ⟨-‖A‖, fun e he ↦ ?_⟩
  obtain ⟨W, hW, -, hb⟩ := exists_of_mem_minMaxBounds t hS he
  have hne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW; omega
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h1 := (abs_le.mp ((RCLike.abs_re_le_norm ⟪x, compress t T x⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) _ _))).1
  have h2 := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
  have h3 := hb x hxW
  have h4 : ‖x‖ * ‖compress t T x‖ ≤ ‖x‖ * (‖A‖ * ‖x‖) := h2
  have h5 : -(‖A‖ * ‖x‖ ^ 2) ≤ e * ‖x‖ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hpos

end Compression

namespace StrongCoupling

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

section General

variable {F : Type*} [AddCommGroup F] [DecidableEq F] (Λ : Lattice V E) {ι : Type*} [Fintype ι]
  {u : ι → E → F} {c : ι → ℂ} {f h : F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}

omit [DecidableEq V] [DecidableEq E] in
/-- **Moving the flux changes the electric energy only**: a map `σ` of the fluxes that is a
translation, or a reflection and a translation, preserves the matrix elements of the magnetic term,
in which both orientations of every plaquette occur. -/
theorem compressAlong_eq_add (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, c p • (raise (u p) + lower (u p))) {σ : (E → F) → E → F} {w : E → F}
    (hσ : (∀ l, σ l = l + w) ∨ ∀ l, σ l = -l + w) (s : Finset (E → F)) :
    compressAlong σ s T = compress s T +
      compress s (diagEnd fun l ↦ ((∑ e, (f (σ l e) - f (l e)) : ℝ) : ℂ)) := by
  have key : ∀ l l' : E → F, T (Finsupp.single (σ l) 1) (σ l') = T (Finsupp.single l 1) l' +
      diagEnd (𝕜 := ℂ) (fun l ↦ ((∑ e, (f (σ l e) - f (l e)) : ℝ) : ℂ))
        (Finsupp.single l 1) l' := by
    intro l l'
    have hinj : σ l = σ l' ↔ l = l' := by
      rcases hσ with h | h <;> simp [h]
    have hpl : ∀ p, ((if σ l + u p = σ l' then (1 : ℂ) else 0) +
        if σ l - u p = σ l' then 1 else 0) =
        (if l + u p = l' then 1 else 0) + if l - u p = l' then 1 else 0 := by
      intro p
      rcases hσ with h | h
      · have h1 : σ l + u p = σ l' ↔ l + u p = l' := by
          rw [h, h, add_right_comm, add_left_inj]
        have h2 : σ l - u p = σ l' ↔ l - u p = l' := by
          rw [h, h, add_sub_right_comm, add_left_inj]
        simp only [h1, h2]
      · have h1 : σ l + u p = σ l' ↔ l - u p = l' := by
          rw [h, h, add_right_comm, add_left_inj, ← neg_inj, neg_neg, neg_add, neg_neg,
            ← sub_eq_add_neg]
        have h2 : σ l - u p = σ l' ↔ l + u p = l' := by
          rw [h, h, add_sub_right_comm, add_left_inj, ← neg_inj, neg_neg, neg_sub, sub_neg_eq_add,
            add_comm]
        simp only [h1, h2]
        exact add_comm _ _
    rw [hT]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, diagEnd_single,
      raise_single, lower_single, mul_one, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, hinj, hpl]
    split_ifs
    · rw [Finset.sum_sub_distrib]
      push_cast
      ring
    · ring
  ext x l'
  rw [LinearMap.add_apply, PiLp.add_apply, compressAlong_apply, compress_apply, compress_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [key, add_mul]

omit [DecidableEq E] in
/-- **A trial state with charges from one without**: if `f(a + b) + f(-a + b) ≤ 2 f(a) + 2 h(b)`,
every Rayleigh bound `e` of the sector without charges gives the Rayleigh bound
`e + Σ_e h(w_e)` of the sector with the charges `div w`. -/
theorem add_mem_minMaxBounds_divergence
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, c p • (raise (u p) + lower (u p)))
    (hf : ∀ a b, f (a + b) + f (-a + b) ≤ 2 * f a + 2 * h b) (w : E → F) {e : ℝ}
    (he : e ∈ minMaxBounds T {l | Λ.divergence l = 0} 0) :
    e + ∑ i, h (w i) ∈ minMaxBounds T {l | Λ.divergence l = Λ.divergence w} 0 := by
  obtain ⟨s, W, hs, hW, hb⟩ := he
  have hne : W ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hW; omega
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hbx := hb x hxW
  -- A moved trial state whose energy is low enough gives the bound.
  have hmove : ∀ σ : (E → F) → E → F, ((∀ l, σ l = l + w) ∨ ∀ l, σ l = -l + w) →
      RCLike.re ⟪x, compressAlong σ s T x⟫_ℂ ≤ (e + ∑ i, h (w i)) * ‖x‖ ^ 2 →
      e + ∑ i, h (w i) ∈ minMaxBounds T {l | Λ.divergence l = Λ.divergence w} 0 := by
    intro σ hσ hle
    have hinj : Set.InjOn σ s := fun l _ l' _ hl ↦ by
      rcases hσ with h | h <;> simpa [h] using hl
    have hst : ∀ l ∈ s, σ l ∈ s.image σ := fun l hl ↦ Finset.mem_image_of_mem σ hl
    refine mem_minMaxBounds_zero (s := s.image σ) (x := embedAlong σ s (s.image σ) x) ?_ ?_ ?_
    · intro l' hl'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl')
      have h0 : Λ.divergence l = 0 := hs hl
      funext v
      have h0v : Λ.divergence l v = 0 := congrFun h0 v
      rcases hσ with h | h <;> simp [h, Lattice.divergence_add, Lattice.divergence_neg, h0v]
    · exact fun h ↦ hx0 (embedAlong_injective hst hinj (by rw [h, map_zero]))
    · rwa [inner_embedAlong_compress hst, norm_embedAlong hst hinj]
  -- The two moved states have together at most twice the energy allowed.
  have hen : ∀ σ : (E → F) → E → F, ((∀ l, σ l = l + w) ∨ ∀ l, σ l = -l + w) →
      RCLike.re ⟪x, compressAlong σ s T x⟫_ℂ = RCLike.re ⟪x, compress s T x⟫_ℂ +
        ∑ l : s, (∑ i, (f (σ l i) - f (l.1 i))) * ‖x l‖ ^ 2 := fun σ hσ ↦ by
    rw [compressAlong_eq_add hT hσ, LinearMap.add_apply, inner_add_right, map_add,
      re_inner_compress_diagEnd_ofReal]
  have hsum : (∑ l : s, (∑ i, (f ((l.1 + w) i) - f (l.1 i))) * ‖x l‖ ^ 2) +
      ∑ l : s, (∑ i, (f ((-l.1 + w) i) - f (l.1 i))) * ‖x l‖ ^ 2 ≤
        2 * (∑ i, h (w i)) * ‖x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [← add_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
    have := hf (l.1 i) (w i)
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith
  have h1 := hen (fun l ↦ l + w) (Or.inl fun _ ↦ rfl)
  have h2 := hen (fun l ↦ -l + w) (Or.inr fun _ ↦ rfl)
  by_contra hcon
  have h3 := lt_of_not_ge (mt (hmove (fun l ↦ l + w) (Or.inl fun _ ↦ rfl)) hcon)
  have h4 := lt_of_not_ge (mt (hmove (fun l ↦ -l + w) (Or.inr fun _ ↦ rfl)) hcon)
  linarith

omit [DecidableEq E] in
/-- **The energy of static charges is at most the vacuum energy plus the electric energy of any
flux with these charges**, when `f(a + b) + f(-a + b) ≤ 2 f(a) + 2 h(b)` for the electric energy `f`
of a link. No assumption is made on the size of the magnetic term. -/
theorem minMaxValue_divergence_le
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, c p • (raise (u p) + lower (u p)))
    (hf : ∀ a b, f (a + b) + f (-a + b) ≤ 2 * f a + 2 * h b) (w : E → F)
    (hbdd : BddBelow (minMaxBounds T {l | Λ.divergence l = Λ.divergence w} 0)) :
    minMaxValue T {l | Λ.divergence l = Λ.divergence w} 0 ≤
      minMaxValue T {l | Λ.divergence l = 0} 0 + ∑ i, h (w i) := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (minMaxBounds_nonempty _ (s := {0}) ?_ (by simp)) fun e he ↦ ?_
  · rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact funext fun v ↦ Lattice.divergence_zero v
  · rw [sub_le_iff_le_add]
    exact csInf_le hbdd (add_mem_minMaxBounds_divergence Λ hT hf w he)

omit [DecidableEq F] in
/-- The flux `a` sent along a path has the charges `a` at its start and `-a` at its end. -/
theorem divergence_flow_smul (a : F) {x y : V} (p : Λ.Path x y) :
    Λ.divergence (fun e ↦ p.flow e • a) = Lattice.pairCharge x y a := by
  funext v
  rw [Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow]
  simp only [Lattice.pairCharge, Pi.sub_apply, Pi.single_apply, eq_comm (a := v), sub_smul,
    ite_smul, one_smul, zero_smul]

end General

variable {P : Type*} [Fintype V] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-! ### Compact QED at every coupling -/

/-- **The energy of static charges in untruncated compact QED**, on every finite lattice and at
every coupling: for any integer flux `w`, the infimum of the spectrum with the charges `div w` is at
most that without charges plus the electric energy `(g²/2) Σ_e w_e²` of `w`. -/
theorem minMaxValue_fluxSector_divergence_le (g : ℝ) (w : E → ℤ) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Λ.divergence w)) 0 ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 +
        g ^ 2 / 2 * ∑ e, (w e : ℝ) ^ 2 := by
  rw [Finset.mul_sum]
  refine minMaxValue_divergence_le Λ (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2)
    (h := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (u := fun p ↦ (plaq p).2.flow)
    (c := fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) ?_ (fun a b ↦ ?_) w
    ⟨_, fun _ he ↦ neg_le_of_mem_minMaxBounds_hamiltonianKS Λ plaq he⟩
  · rw [hamiltonianKS_eq, ← diagEnd_const_mul]
    congr 2
    funext l
    push_cast
    rw [Finset.mul_sum]
  · push_cast
    exact le_of_eq (by ring)

/-- **The static potential is at most that of a flux tube**: if a path of `n` links, none followed
twice, joins `x` to `y`, the charges `q` at `x` and `-q` at `y` cost at most `(g²/2) q² n`, on every
finite lattice and at every coupling. So the string tension is at most its value `g²/2` at the order
zero in the magnetic term (arXiv:1503.02312v2, lines 1133–1157). -/
theorem minMaxValue_pairCharge_le (g : ℝ) (q : ℤ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) :
    minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Lattice.pairCharge x y q)) 0 ≤
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 +
        g ^ 2 / 2 * (q : ℝ) ^ 2 * p.length := by
  have h := minMaxValue_fluxSector_divergence_le Λ plaq g fun e ↦ p.flow e • q
  rw [divergence_flow_smul] at h
  refine h.trans_eq ?_
  rw [Lattice.Path.sum_flow_smul_eq_length_mul (h := fun a : ℤ ↦ (a : ℝ) ^ 2) (by simp) (by simp)
    q p hp]
  ring

/-! ### The `ℤ_N` theory at every coupling -/

/-- **The static potential of the `ℤ_N` theory is at most that of a flux tube**: if a path of `n`
links, none followed twice, joins `x` to `y`, the charges `q` at `x` and `-q` at `y` cost at most
`λ (1 - cos(2π q / N)) n`, on every finite lattice, for `λ ≥ 0` and every magnetic coupling `β`. -/
theorem minMaxValue_pairCharge_hamiltonianZN_le {N : ℕ} [NeZero N] {lam : ℝ} (hlam : 0 ≤ lam)
    (β : ℝ) (q : ZMod N) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length) :
    minMaxValue (hamiltonianZN Λ plaq N lam β)
        {l | Λ.divergence l = Lattice.pairCharge x y q} 0 ≤
      minMaxValue (hamiltonianZN Λ plaq N lam β) {l | Λ.divergence l = 0} 0 +
        lam * (1 - cos (2 * π / N * q.val)) * p.length := by
  have hcos : ∀ m : ℤ, cos (2 * π / N * ((m : ZMod N).val : ℝ)) = cos (2 * π / N * m) :=
    cos_val_intCast
  have h := minMaxValue_divergence_le Λ (T := hamiltonianZN Λ plaq N lam β)
    (f := fun a : ZMod N ↦ -lam * cos (2 * π / N * a.val))
    (h := fun a : ZMod N ↦ lam * (1 - cos (2 * π / N * a.val)))
    (u := fun p ↦ reduce E N (plaq p).2.flow) (c := fun _ ↦ ((-(β / 2) : ℝ) : ℂ)) ?_
    (fun a b ↦ ?_) (fun e ↦ p.flow e • q)
    (bddBelow_minMaxBounds_of_subset Finset.univ (fun _ _ ↦ by simp) 0)
  · rw [divergence_flow_smul] at h
    refine h.trans_eq ?_
    rw [Lattice.Path.sum_flow_smul_eq_length_mul
      (h := fun a : ZMod N ↦ lam * (1 - cos (2 * π / N * a.val))) (by simp) (fun a ↦ ?_) q p hp]
    · ring
    · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
      simp only [← Int.cast_neg, hcos]
      rw [Int.cast_neg, mul_neg, cos_neg]
  · rw [hamiltonianZN_eq]
    simp only [Finset.mul_sum]
  · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective b
    rw [← Int.cast_neg, ← Int.cast_add, ← Int.cast_add, hcos, hcos, hcos, hcos]
    push_cast
    rw [mul_add, mul_add, mul_neg, cos_add, cos_add, cos_neg, sin_neg]
    have h1 := cos_le_one (2 * π / N * (m : ℝ))
    have h2 := cos_le_one (2 * π / N * (n : ℝ))
    nlinarith [mul_nonneg hlam (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]

/-! ### Two-sided bounds at strong coupling -/

/-- **The string tension of untruncated compact QED at strong coupling**: let every plaquette have
at most `k` links, every link lie in at most `d` plaquettes and `4 e d (k + 1) ≤ g⁴`. For a
shortest path `p` from `x` to `y ≠ x`, of `n` links, the charges `q ≠ 0` at `x` and `-q` at `y`
cost at least `(g²/2 - 2 e d / g²) n` and at most `(g²/2) q² n`. For unit charges the energy per
link lies in `[g²/2 - 2 e d / g², g²/2]`, on every such lattice. -/
theorem string_tension_bounds {g : ℝ} (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * exp 1 * d * (k + 1) ≤ g ^ 4) {x y : V} (hxy : x ≠ y) {q : ℤ} (hq : q ≠ 0)
    (p : Λ.Path x y) (hp : ∀ r : Λ.Path x y, p.length ≤ r.length) :
    (g ^ 2 / 2 - 2 * exp 1 * d / g ^ 2) * p.length ≤
        minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Lattice.pairCharge x y q)) 0 -
          minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 ∧
      minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ (Lattice.pairCharge x y q)) 0 -
          minMaxValue (hamiltonianKS Λ plaq g) (fluxSector Λ 0) 0 ≤
        g ^ 2 / 2 * (q : ℝ) ^ 2 * p.length :=
  ⟨le_sub_iff_add_le'.mpr
      (linear_confinement_hamiltonianKS Λ plaq hg hk hplaq hlink hstrong hxy hq hp ⟨p⟩),
    sub_le_iff_le_add'.mpr
      (minMaxValue_pairCharge_le Λ plaq g q p (p.card_links_eq_length_of_shortest hp))⟩

/-- **The string tension of untruncated compact QED on the hypercubic torus** `(ℤ_L)^D`, `L ≥ 4`,
for `g⁴ ≥ 40 e (D - 1)`: any `x ≠ y` are joined by a shortest path, and with `n` its number of
links, the static potential of the charges `q ≠ 0` at `x` and `-q` at `y` lies between
`(g²/2 - 4 e (D - 1) / g²) n` and `(g²/2) q² n`. The constants do not depend on `L`. -/
theorem hypercubic_string_tension {L D : ℕ} [NeZero L] (hL : 4 ≤ L) {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * exp 1 * (D - 1 : ℕ) ≤ g ^ 4) {x y : Fin D → ZMod L} (hxy : x ≠ y) :
    let H := hamiltonianKS (hypercubicTorus L D) (hypercubicSquares L D) g
    let U : ℤ → ℝ := fun q ↦
      minMaxValue H (fluxSector (hypercubicTorus L D) (Lattice.pairCharge x y q)) 0 -
        minMaxValue H (fluxSector (hypercubicTorus L D) 0) 0
    ∃ p : (hypercubicTorus L D).Path x y,
      (∀ r : (hypercubicTorus L D).Path x y, p.length ≤ r.length) ∧ ∀ q : ℤ, q ≠ 0 →
        (g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2) * p.length ≤ U q ∧
          U q ≤ g ^ 2 / 2 * (q : ℝ) ^ 2 * p.length := by
  have : Fact (1 < L) := ⟨by omega⟩
  intro H U
  obtain ⟨p, hp⟩ := Lattice.Path.exists_shortest (hypercubicTorus_connected x y)
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have h := string_tension_bounds (hypercubicTorus L D) (hypercubicSquares L D) hg (k := 4)
    (d := 2 * (D - 1)) (by norm_num) (fun p ↦ (card_links_hypercubicSquares p).le)
    card_filter_mem_links_hypercubicSquares_le (by push_cast; linarith) hxy hq p hp
  have hδ : g ^ 2 / 2 - 2 * exp 1 * (2 * (D - 1) : ℕ) / g ^ 2 =
      g ^ 2 / 2 - 4 * exp 1 * (D - 1 : ℕ) / g ^ 2 := by
    push_cast
    ring
  rwa [hδ] at h

end StrongCoupling

end LGT

end
