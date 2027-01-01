# The spectral criterion for intrinsic sign problems

## The claim

A. Smith, O. Golan, Z. Ringel, arXiv:2005.05343, line 475 of the TeX source: "we have found numerically that the first
one thousand SU(2)_k TQFTs, as well as the bosonic Laughlin theories with ν = 1/Q for Q ∈ 2ℕ up to 1000, all have intrinsic
sign problems by these criteria." The companion paper of the same authors, arXiv:2005.05566, lines 1684–1691, says the same of "all of
the first one-thousand bosonic Laughlin phases (q even), fermionic Laughlin phases (q odd), and SU(2)_k Chern–Simons
theories".

The criterion: for a phase with a sign-free Hamiltonian the numbers `θ_a exp(-2πi c/24)` form a disjoint union of complete
sets of roots of unity. The sources prove it for abelian phases that are not chiral. For chiral phases they state it as
a conjecture (Conjectures 1 and 1F of arXiv:2005.05566).

## What is proved in Lean

`LGTLean/Models/SignProblem/ModularSpectrum.lean`, with the spins and central charges of Table I of arXiv:2005.05566:

| Family | Declaration |
|---|---|
| `SU(2)_k`, all `k ≥ 1` | `not_isUnionOfCompleteSets_su2` |
| Bosonic Laughlin, all even `q ≥ 2` | `not_isUnionOfCompleteSets_laughlinBoson` |
| Fermionic Laughlin, all odd `q` | `not_isUnionOfCompleteSets_laughlinFermion` |

*Proof.* A nonempty union of complete sets contains `1` and the inverse of each element. For `SU(2)_k` put `N = k + 2`; the
exponents are `n²/(4N) - 1/8`, `n = 1, …, N - 1`. That `1` occurs gives `2n² = N (1 + 8m)`, so `N` is even. The inverses of the
elements `n = 1, 2` give squares congruent to `N - 1` and `N - 4` modulo `4`, so `N ≡ 1` modulo `4`, a contradiction. The Laughlin
phases are similar, modulo `4` for even `q` and modulo `3` for odd `q`.

## What is not claimed

The theorems are about the spectra. That the criterion implies a sign problem is not formalized and is a conjecture of
the sources for these chiral phases.

For the bosonic families the physical conclusion has another argument in the literature: arXiv:2503.21925, lines
137 and 514–526, derives that a sign-free bosonic topological order has `c ≡ 0` modulo `12`, while here `0 < c < 3`. Earlier
papers cited there derive sign problems from a nonzero central charge. So the new part is that the spectral criterion
detects every member of the families. A search in December 2026 found no proof of this; it was not exhaustive.

The conjecture of arXiv:2005.05343, line 490, that all phases with non-abelian excitations have intrinsic sign
problems, is contradicted by the sign-free quantum doubles of arXiv:2503.21925 and arXiv:2509.03708.
