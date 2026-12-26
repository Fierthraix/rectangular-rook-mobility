# The maximum number of rook moves on a rectangle

Place any number of same-color rooks on a board with no other pieces. A move goes to an empty cell on the same row or column without jumping a rook. Each source and destination pair counts separately. What placement gives the most moves?

The exact answer for **every pair of positive side lengths** is proved in [Rooks.lean](Rooks.lean). [The paper proof](Proof.md) gives the formula, explicit maximizing placements and elementary certificates for the upper bounds.

For example, six rows and nine columns allow **122** moves. The perimeter without its corners gives 120. For both sides at least seven, that perimeter arrangement is optimal.

Write the shorter side first as $m$ and the longer as $n$.

| Shorter side | Maximum |
|---|---|
| 1 | $\max(n-1,2n-4)$ |
| 2 | $4$ at $n=2$, $7$ at $n=3$, then $4n-6$ |
| 3 | $6n-6$ |
| 4 | $9n-8$ |
| 5 | $12n-12$ |
| 6 | $76$ at $n=6$, $91$ at $n=7$, then $16n-22$ |
| at least 7 | $4(m-2)(n-2)+8$ |

## What was known

[Peter Kagey’s Problem 17](https://peterkagey.com/problems/017/) lists changing queens to rooks and changing the square to a rectangle as separate variants. This result considers their intersection. The [square formula](https://oeis.org/A278211) has [prior proofs](https://github.com/lefttosolve2/open-math-agents/issues/352220). In particular [pankajarm’s formalization](https://github.com/lefttosolve2/open-math-agents/pull/351287) uses the doubled charge idea. The large rectangle adapts that technique. The work here includes all narrow and exceptional rectangles and a finite certificate method that proves the unbounded statement. No earlier full rectangular formula was found in the literature search. Priority is unverified.

## What Lean checks

```lean
theorem Rook.rook_maximum (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsGreatest (Rook.scores m n) (Rook.formula (min m n) (max m n))
```

A board is a Boolean function. Only entries inside the specified rectangle are read. The possible scores are the counts over all such boards. `Rook.legal_iff` relates each arrival from a given side to a unique unobstructed source. The four readings count all moves. `IsGreatest` proves the bound and its attainment.

The checker verifies 45 small templates. In a long line, only four cells at each end can contribute a positive charge. The interior can be replaced by a single representative. `Rook.certify` proves that copying it back preserves feasibility of the bound and sharpness for the attaining placement. `Rook.sum_lift` evaluates the demand totals after this expansion. `Rook.checked` and `Rook.arith` use kernel reduction on the finite cases. No external enumeration is trusted.

## Reproduction

On a fresh checkout with elan and Python 3, run

```sh
lake exe cache get
lake build Rooks
lake env lean -j1 Rooks.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
```

The [clean check](Lean-check.txt) used Lean v4.24.0 commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and mathlib v4.24.0 commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The Lake manifest pins dependencies. The local direct command was `lean -j1 -M 3900 -o Rooks.olean Rooks.lean` with the pinned dependencies on the search path. Slow external storage required Lean's buffered module reader. The release libraries were linked to the same-tag module reader and shell built without memory mapping, with version checks enabled. The kernel and tactics are unchanged. All 13 axiom reports contain only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The separate [exact test](check.py) traces rays directly on 321,358 placements across all board sizes of area at most 16 up to transposition, and checks constructions on 856 selected boards. The unbounded conclusion is proved independently of these tests.

@Fierthraix · [MIT](LICENSE). OpenAI Codex developed the argument, Lean proof, checks and exposition. This result has not undergone independent human peer review.
