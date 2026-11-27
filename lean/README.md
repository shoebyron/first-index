# A counterexample to first-index log-concavity

For the ordinary, unnormalized inverse Kazhdan–Lusztig polynomial of a matroid, write the first three coefficients as a, b, c. Section 8 of [Badalov's paper](https://arxiv.org/abs/2609.13417) asks whether every polynomial of degree at least two satisfies b² ≥ ac. This project constructs a finite simple, round, 3-connected matroid of rank five with c > 0 and b² < ac. Five is the least possible rank. The same family makes b²/(ac) arbitrarily small.

Read **ResearchNote.pdf** for the three-page mathematical proof. **FirstIndex.lean** contains the formal statement and its negation. Its imports are included here. **Verification.txt** records the Lean replay. **ArithmeticVerification.txt** records a separate flag-count computation.

## Where to inspect the proof

| Question | Lean declaration |
| --- | --- |
| What is the exact proposition and does the witness have polynomial degree two? | `FirstIndex.UniversalFirstIndex`, `FirstIndex.counterexample`, `FirstIndex.universalFirstIndex_false` |
| Could a different assignment satisfying the published definition change the answer? | `FirstIndex.failure_for_every_published_solution` includes existence, then proves strict failure for every such assignment on the same witness. |
| What published equations define this polynomial? | `BadalovMatroid.PublishedConditions` and `BadalovMatroid.publishedZ` in **MatroidPublishedZ.lean**. The sum is over Mathlib's actual closed interval of flats, with Mathlib's Möbius function. |
| Where are existence and uniqueness established? | `BadalovMatroid.inverseCoeff_published_conditions` and `BadalovMatroid.inverseCoeff_unique_published` for real intervals of rank difference at most five. |
| How do we know the exact numbers come from a matroid? | `BadalovMatroid.q17` starts from the pinned finite-field construction and proves the three integer coefficients for one finite Mathlib matroid. |
| Does the failure persist under connectivity restrictions? | `BadalovMatroid.family` proves the inequality on a simple, round, 3-connected example for every prime power q ≥ 16. **ThreeConnectivity.lean** states 3-connectivity by the partition rank inequalities. |
| How large can the failure be? | `BadalovMatroid.unbounded` and `BadalovMatroid.family_ratio`. For R = b²/(ac), the latter proves 18/q − 39/q² < R < 18/q and abs(qR − 18) < 39/q. |
| What are the consequences at low rank? | `FirstIndex.small_rank` rules out degree two through rank four. `FirstIndex.normalized_counterexample` proves the binomially normalized quadratic is strictly positive on the real line. |

The existing public question is stated in a research paper. The Lean statement in this project is a new formalization. Its independent specification is Theorem 2.2 of [Braden, Ferroni, Matherne and Nepal](https://jpmather.math.ncsu.edu/documents/iklpmud.pdf#page=5). The rank-five comparison suffices because the witness has rank five and the recursion uses its subintervals. The rank, integer polynomial, coefficient, degree, and Möbius function use Mathlib. The paper's final observation about direct sums uses Gao and Xie's published multiplicativity lemma. That observation is a written corollary.

## Repeat the checks

For the independent arithmetic calculation, use Python 3.9 or later.

```sh
python3 verify_flags.py
```

For the Lean proof, use a normal Lean installation with elan, Lake, Python 3 and a network connection to fetch the public dependencies. In this directory run

```sh
lake exe cache get
lake env python3 check_lean.py
```

The project pins Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The Python driver builds every included Lean module from source into a new temporary directory, with warnings treated as errors. It rejects unexpected axioms in the printed dependency reports. On the checked run, the main theorems report only `propext`, `Classical.choice`, and `Quot.sound`. For an existing installation with these exact dependencies already on `LEAN_PATH`, running `python3 check_lean.py` directly performs the same replay.

## Attribution and publication status

The nine Lean files in **Conjectures/** are the unmodified [Davis project sources](https://github.com/1337isnot1337/solved-conjectures/pull/569) at commit `9ac4f948087d29df4780dabf0cec631dac9a948a`. Their original license is included. That project credits the hyperplane-coalescence construction to [Bérczi, Coron, Eur and Li](https://arxiv.org/abs/2610.17135) and uses it for the Caiolo–Ferroni–Hoster dual Chow problem. The present argument uses the flags of those matroids to resolve a different inequality. Badalov's [supplement](https://doi.org/10.6084/m9.figshare.33472711.v2) already uses equivalent rank-five coefficient identities.

These materials are a research draft. The historical priority search and the mathematical correspondence between a paper and its formalization remain open to independent review.
