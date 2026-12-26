# Strong fragmentation of the bilayer dimer model without flux: argument for checking

**Status: argument on paper, with finite checks by computer.** In Lean are Fact 0 and section 2 (Lemmas 1 and 2, with
`Γ` replaced by a quotient, see there). Sections 1 (for the windows of 18 columns), 3, 4 and 5 are not in Lean, and so the claim is not.
Written to be checked by someone who has not seen the rest. The model and the literature are in
`dynamics_candidates.md`, section on arXiv:2011.10055.

## Statement

**Claim.** Open cylinder of circumference 4 and length `X ≥ 22`, two layers. Let `N_X(0)` be the number of states with
flux `W = 0`. Every fragment `F` (class of states connected by flips) with `W = 0` satisfies

> `|F| / N_X(0) ≤ 660 (X + 1) e^{-n p / 8}`, with `n = ⌊X / 22⌋` and `p = 1/3727628949871526691279343 > 0`.

So the part of the largest fragment is exponentially small in `X`. The rate obtained is far from the real one. For
circumference 6 the same holds with other constants (last section). arXiv:2011.10055, lines 497 and 503, concludes
from the subcharges `Q_φ` that the model is only weakly fragmented at `W = 0`.

`python3 scripts/bilayer_dimer_constants.py` does all finite checks marked **[C]**, in exact arithmetic.

## 0. Setting

Sites `(x, y, z)`, `0 ≤ x < X`, `y ∈ ℤ/4`, `z ∈ {0, 1}`. A state has one dimer at every site. `b_z(x, y)` is the number of
dimers in the layer `z` on the link from `(x, y)` to `(x, y + 1)`, `h(x, y)` the one between the layers. With
`sgn(x, y) = (-1)^{x+y}`:

- `φ(x, y) = Σ_{x' < x} sgn(x', y) (b_0(x', y) - b_1(x', y))`, the chirality; `W = φ(X, y)` for any `y`
  (`flux_add_one` in Lean).
- A dimer between the layers at `(x, y)` is the letter `a_φ^{ε}` with `φ = φ(x, y)`, `ε = sgn(x, y)`.
- The *word* `w(s)` is the product of all letters in the order of `x`, in the group
  `Γ = ⟨ a_φ, φ ∈ ℤ | a_φ a_ψ = a_ψ a_φ for |φ - ψ| ≤ 1 ⟩`.

**Fact 0** (Lean: `Flip.word_eq`, `Connected.word_eq`, `IsState.abs_chirality_sub_lt`). The order in one column does not
matter, and `w` is constant on every fragment.

A *mask* is a set of the 8 sites of a column. For a state let `M_x` be the set of sites `(y, z)` with a dimer from `x` to
`x + 1`, `M_{-1} = M_{X-1} = ∅`. Let `T(m, m')` be the number of ways to fill one column with the mask `m` coming from the
left and `m'` going to the right. `T` is symmetric, since the condition at a site is that the numbers of dimers add up to
1. The number of states is `N_X = (T^X)(∅, ∅)`. Let `R` be the set of masks reachable from `∅`.

**[C]** `|R| = 70`. Every `m ∈ R` has `T²(m, ∅) ≥ 1`. For all `m, m' ∈ R`, `T²(m, m') ≤ T²(m, ∅)`. The sum of all
entries of `T` on `R` is 659. Also `T(∅, ∅) ≥ 1`.

## 1. The pieces

A stretch of columns is *closed* if the masks at its two ends are empty. Then `φ` does not depend on `y` at its
two ends, since `φ(x, y) - φ(x, y + 1) = ± (`dimers arriving at `(x, y + 1)` from the left in layer 0, minus layer 1`)`
(`chirality_sub` in Lean).

*The base piece `P`*, 3 columns, dimers as sets of `y`:

| column | to the right, layer 0 | to the right, layer 1 | `b_0` | `b_1` | `h` |
|---|---|---|---|---|---|
| 0 | 0, 1 | 1, 2 | 2 | 3 | – |
| 1 | 2 | 0 | – | – | 3 |
| 2 | – | – | 3 | 2 | 1 |

`P'` is `P` with the layers exchanged and rotated by `y ↦ y - 1`. Both are closed and have flux 0. If the piece begins at a
column with chirality `φ`, its letters are, in this order **[C]**:

| | begins at even `x` | begins at odd `x` |
|---|---|---|
| `P` | `a_{φ+1} a_φ^{-1} = x` | `a_{φ-1}^{-1} a_φ = y^{-1}` |
| `P'` | `a_{φ+1}^{-1} a_φ = x^{-1}` | `a_{φ-1} a_φ^{-1} = y` |

where `x = x_φ := a_{φ+1} a_φ^{-1}`, `y = y_φ := a_{φ-1} a_φ^{-1}`; the two letters of a piece commute.

*The eight window states.* For `b = (b_1, b_2, b_3) ∈ {±1}³` let `S_b` be the six pieces, 18 columns, beginning at an
even `x`, with the word

> `e_b = α_b β_b`, `α_b = x^{b_1} y^{b_2} x^{b_3}`, `β_b = y^{b_1} x^{b_2} y^{b_3}`.

**Exchange.** Let a state coincide with some `S_b` on the columns `[x_0, x_0 + 18)`, `x_0` even. Replace `S_b` by `S_{b'}`. The
result is a state: the condition of one dimer at every site involves, for sites outside, only dimers outside and the masks at the
ends of the window, which are empty before and after; for sites inside it holds since `S_{b'}` is closed. All
dimers outside are unchanged. Since both pieces have flux 0 at every `y`, the chiralities at all `x ≥ x_0 + 18` are unchanged, and
so are `W` and all letters outside. The chirality `φ` at `x_0` depends only on the columns before `x_0`. So only the
factor `e_b` in the word changes, to `e_{b'}` with the same `φ`.

## 2. One factor `1/√2` for every window

**Lemma 1.** Let `Γ` act on finitely supported `f : Γ → ℝ` by `(g f)(w) = f(g^{-1} w)`, `‖f‖² = Σ f(w)²`. For every `φ` and the
eight elements `e_b` built from `x_φ`, `y_φ`: `‖ (1/8) Σ_b e_b f ‖ ≤ (1/√2) ‖f‖`.

*Proof.* Let `F` be the free group on `x, y`. There is a homomorphism `π : Γ → F` with `a_{φ+1} ↦ x`, `a_{φ-1} ↦ y` and all other
letters `↦ 1`: of all pairs of generators only these two have images that do not commute, and there is no relation between them, since
`(φ+1) - (φ-1) = 2 > 1`. Then `π(x_φ) = x`, `π(y_φ) = y`. Let

- `B_b ⊂ F` be the reduced words that begin with `β_b^{-1}`, and `A_b ⊂ F` those that begin with `α_b`.

The eight `α_b` are different reduced words of length 3, and so are the `β_b^{-1}`. So the `A_b` are pairwise disjoint, and the
`B_b` are pairwise disjoint. If `g ∉ B_b`, then in `β_b g` at most two letters of `β_b` cancel, the first letter `y^{b_1}`
of `β_b` stays, and `α_b β_b g` begins with `α_b`, whose last letter is a power of `x`. So `e_b (F ∖ B_b) ⊂ A_b`.

Write `f_b = f · 1[π(·) ∈ B_b]` and `f = f_b + f_b'`. The functions `e_b f_b'` have supports in the disjoint sets
`π^{-1}(A_b)`, so `‖Σ_b e_b f_b'‖² = Σ_b ‖f_b'‖² ≤ 8 ‖f‖²`. For the others, `‖Σ_b e_b f_b‖ ≤ Σ_b ‖f_b‖ ≤ √8 (Σ_b ‖f_b‖²)^{1/2} ≤ √8 ‖f‖`,
since the `f_b` have disjoint supports. Together `‖Σ_b e_b f‖ ≤ 2 √8 ‖f‖`, and `2 √8 / 8 = 1/√2`. ∎

**Lemma 2.** Let `u_0, …, u_k ∈ Γ` and `φ_1, …, φ_k ∈ ℤ`, and let `b^{(1)}, …, b^{(k)}` be independent and uniform in
`{±1}³`. For every `g ∈ Γ`, the probability of `u_0 e^{(1)} u_1 e^{(2)} ⋯ e^{(k)} u_k = g` is at most `2^{-k/2}`, where
`e^{(i)}` is `e_{b^{(i)}}` built from `x_{φ_i}`, `y_{φ_i}`.

*Proof.* The distribution of the product is `μ = u_0 E_1 u_1 E_2 ⋯ E_k δ_{u_k}` with `E_i` the averages of Lemma 1. The `u_i` keep the
norm, so `‖μ‖ ≤ 2^{-k/2}`, and `μ(g) ≤ ‖μ‖`. ∎

*In Lean:* `PingPong.energy_le` (Lemma 1 for any `n` elements with such sets, with `2 √n`), `productCount_sq_le`,
`pingPong_eightWord` in `LGTLean/Net/PingPongCount.lean`, and `windowCount_sq_le` in
`LGTLean/Models/BilayerDimer/WordCount.lean`: at most `32^{k/2}` of the `8^k` choices give the same element. There the group is
`ℤ → F`, one copy of the free group for every `φ`, instead of `Γ`; the letters satisfy the same relations (`commute_allLetters`), so
Fact 0 applies.

(An earlier version of this step used the average of `x^{±1} y^{±1}` over the four signs, of norm `√(27/32)`, from the free
multiplicative convolution of two arcsine laws. It is not needed.)

## 3. Many windows

Let `n = ⌊X/22⌋` and divide the first `22 n` columns into blocks of length 22. The window of a block consists of its columns 2 to 19;
it begins at an even `x`. The window is *marked* if the state there is one of the eight `S_b`. Let `k(s)` be the
number of marked windows.

**Lemma 3.** Among all `N_X` states, the part with `k(s) ≤ n p / 2` is at most `e^{-n p / 8}`.

*Proof.* Fix the masks at the ends of all blocks and the columns after the last block. The possible fillings of the blocks are then
independent, and all combinations are states. For a block with the masks `m, m' ∈ R` at its ends there are `T^{22}(m, m')` fillings,
and `T²(m, ∅) · 8 · T²(∅, m')` of them are marked. The minimum of the quotient over all `m, m' ∈ R` with a filling is
**[C]** `p = 1/3727628949871526691279343`. So under the uniform distribution of the fillings, the windows are marked
independently with probabilities at least `p`, and the Chernoff bound `P(Bin(n, p) ≤ n p / 2) ≤ e^{-n p / 8}` applies. This holds for
all fixed data, hence for all states. ∎

(The masks at the ends of the blocks are in `R`, because every mask of a state is reached from `∅` at the left end.)

## 4. The condition `W = 0`

**Lemma 4.** `N_X(0) ≥ N_X / (659 (X + 1))` for `X ≥ 4`.

*Proof.* Let `X = 2L`, or `X = 2L + 1`, `L ≥ 2`.

- *Lower bound.* Two states of length `L`, one after the other, give a state of length `2L`, but the signs `sgn` in the second
  half have the factor `(-1)^L`. Let `N_L(W)` be the number of states of length `L` with flux `W`. The exchange of the layers gives
  `N_L(W) = N_L(-W)`, so the factor does not matter, and `N_{2L}(0) ≥ Σ_W N_L(W) N_L(-W) = Σ_W N_L(W)²`. A column adds `-1`, `0` or `1` to
  `φ(·, y)`, so there are at most `2L + 1` values of `W`, and by Cauchy–Schwarz `N_{2L}(0) ≥ N_L² / (2L + 1)`. A further column with
  four dimers between the layers gives `N_{2L+1}(0) ≥ N_{2L}(0)`.
- *Upper bound.* For `m ∈ R`, `T^L(∅, m) = Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, m) ≤ Σ_{m_1} T^{L-2}(∅, m_1) T²(m_1, ∅) = N_L`. So
  `N_{2L} = Σ_{m ∈ R} T^L(∅, m) T^L(m, ∅) ≤ 70 N_L²` and `N_{2L+1} = Σ_{m, m'} T^L(∅, m) T(m, m') T^L(m', ∅) ≤ 659 N_L²`. ∎

## 5. Conclusion

Let `F` be a fragment with `W = 0`, and `g` the value of the word on it. Then `F` is contained in
`{W = 0, w = g, k > np/2} ∪ {k ≤ np/2}`.

- *First set.* Call two states with `W = 0` equivalent if they have the same marked windows and coincide outside of them.
  By the exchange in section 1 a class with `k` marked windows has exactly `8^k` elements: the windows are disjoint, a window stays marked,
  no other window becomes marked or unmarked, and `W` does not change. In a class the word is
  `u_0 e^{(1)} u_1 ⋯ e^{(k)} u_k` with `u_i` and `φ_i` fixed. By Lemma 2 at most the part `2^{-k/2}` of the class
  has `w = g`. So the first set has at most `2^{-np/4} N_X(0)` states.
- *Second set.* By Lemmas 3 and 4 it has at most `e^{-np/8} N_X ≤ 659 (X + 1) e^{-np/8} N_X(0)` states.

Since `2^{-1/4} < e^{-1/8}`, the sum is at most `660 (X + 1) e^{-np/8} N_X(0)`. ∎

The same proof works at any fixed value of `W`, as long as `N_X(W)` is not exponentially small compared to `N_X`.

## 6. Circumference 6

What changes:

- `a_φ` and `a_ψ` commute for `|φ - ψ| ≤ 2` (Fact 0 with `m = 3`). In Lemma 1 use `x = a_{φ+1} a_φ^{-1}` and
  `y = a_{φ+4} a_{φ+3}^{-1}`, and `π` with `a_{φ+1} ↦ x`, `a_{φ+4} ↦ y`, all others `↦ 1`. This is allowed since `4 - 1 = 3 > 2`.
- The pieces **[C]**: for `x^{±1}` a closed piece of 3 columns with flux 0, beginning at an even `x`; for `y^{±1}` one of 9 columns,
  beginning at an odd `x`: three columns with only dimers around the cylinder, each with flux `+1`, a piece of 3 columns, and
  three columns with flux `-1` each. They are printed by the script, which checks that they are states, closed, of flux 0,
  and have these letters in this order. The windows have 36 columns, the blocks 40.
- **[C]** `|R| = 924`, and every `m ∈ R` has `T²(m, ∅) ≥ 1`.
- The constants `p > 0` and the one in Lemma 4 exist by the same argument, but were not computed. In Lemma 4 use
  `T²(m_1, m) ≤ κ T²(m_1, ∅)` with a finite `κ`.

Other circumferences were not checked. Circumference and length going to infinity together is not covered: `p` depends on the
circumference.

## Points where a check is most useful

1. The word in Fact 0 is in the order of `x` and conserved also by the flips in the plaquettes that lie in one layer; there
   the chirality of one site changes, but this site has no dimer between the layers.
2. Lemma 1: `e_b (F ∖ B_b) ⊂ A_b`, and `π` is defined on `Γ`.
3. Section 5: the condition `W = 0` and the marks are the same in a whole class.
4. Whether "weakly fragmented" in the source is meant as the part of the largest sector in the states with `W = 0`. The source
   refers to "the terminology of Ref. [Sala et al.]" (line 503).
