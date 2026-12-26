# Maximum rook mobility on every rectangular board

## Result

On an ordinary chessboard with at least seven rows and seven columns, filling the perimeter except the four corners maximizes the number of legal rook moves. On a narrower board, moving some rooks inside can help. For example, on a $6\times 9$ board the perimeter arrangement gives 120 moves, and the optimum is **122**.

This is a rectangular extension of the rook question in [Peter Kagey's Problem 17](https://peterkagey.com/problems/017/). The author lists the rook and rectangular variants separately. The square-board rook maximum has prior proofs. The literature and the scope of the present result are discussed below.

### Theorem

Let $m,n$ be positive integers with $m\le n$, transposing the board if necessary. A placement is any subset of the $mn$ cells, each occupied cell containing one rook of the same color. There are no other pieces. A move is an ordered pair consisting of an occupied source and an empty destination on the same row or column with no intervening rook. Different sources reaching one destination count separately. The board has no wraparound.

Let $M(m,n)$ be the largest number of moves from any one such placement. Then

| $m$ | $n$ | $M(m,n)$ |
|---|---|---|
| 1 | all | $\max(n-1,2n-4)$ |
| 2 | 2, 3 | 4, 7 respectively |
| 2 | $\ge4$ | $4n-6$ |
| 3 | all | $6n-6$ |
| 4 | all | $9n-8$ |
| 5 | all | $12n-12$ |
| 6 | 6, 7 | 76, 91 respectively |
| 6 | $\ge8$ | $16n-22$ |
| $\ge7$ | all | $4(m-2)(n-2)+8$ |

Here “all” means every $n\ge m$. We prove this by giving an upper bound and an attaining placement in each row.

## 1. A bound from the ends of every line

Number rows and columns from zero. Write $Q$ for the number of rooks. Read each row in both directions and each column in both directions. In each reading let the **gap** be the number of initial empty cells, counting the entire line if it is empty. Write $G$ for the sum of these $2m+2n$ gaps.

In a reading of length $k$ with $r$ rooks and gap $g$, exactly $k-r-g$ empty cells see a rook earlier in that reading. Each gets exactly one move from that side, from the nearest rook. Conversely every move arises in one reading. Thus the move count is
$$
                   4mn-4Q-G. \tag{1}
$$
This handles empty lines and lines with one rook as well.

Assign a nonnegative integer $R_i\le 2n$ to **each** end of row $i$, and $C_j\le 2m$ to each end of column $j$. For a line of length $k$, put
$$
 F(t,x,k)=(t-2x)_+ +(t-2(k-1-x))_+,\qquad z_+=\max(0,z).
$$
Suppose that for every cell $(i,j)$,
$$
                 F(R_i,j,n)+F(C_j,i,m)\le 8. \tag{2}
$$
Then the move count is at most
$$
              4mn-D,\qquad D=\sum_i R_i+\sum_j C_j. \tag{3}
$$

Indeed, pay a demand $t$ at an end using $2g$ and charge any remaining $(t-2g)_+$ to the first rook. Empty lines need no charge. The total charged to a rook at $(i,j)$ cannot exceed the left side of (2), since only directions for which it is first can charge it. Summing over ends gives $2D\le 2G+8Q$. Apply (1).

## 2. Checking the bound for all dimensions

For a word of digits $w_0w_1\dots w_s$ on an axis of length $k$, its value at index $i$ is $w_{\min(i,k-1-i,s)}$. In particular the last digit continues to the center. Read $R$ along the $m$ rows and $C$ along the $n$ columns. For example, the word 4678 on eight columns gives $4,6,7,8,8,7,6,4$.

The table gives the demands, their sum $D$, and small matrices bounding (2). The slashes separate rows of the matrix. Each digit is one cell bound.

| $m$ | $n$ | $R$ | $C$ | $D$ | Bounds for (2) |
|---|---|---|---|---|---|
| 1 | 1 | 2 | 2 | 4 | 8 |
| 1 | 2 | 3 | 2 | 7 | 8 |
| 1 | $\ge3$ | 4 | 2 | $2n+4$ | 8 |
| 2 | 2 | 2 | 4 | 12 | 8 |
| 2 | 3 | 4 | 3 | 17 | 8 |
| 2 | $\ge4$ | 4 | 34 | $4n+6$ | 88 |
| 3 | 3 | 4 | 4 | 24 | 8 |
| 3 | $\ge4$ | 4 | 456 | $6n+6$ | 888 |
| 4 | $\ge4$ | 34 | 567 | $7n+8$ | 878/888 |
| 5 | 5 | 466 | 466 | 52 | 886/888/688 |
| 5 | $\ge6$ | 466 | 4678 | $8n+12$ | 8878/8888/6888 |
| 6 | 6 | 356 | 578 | 68 | 888/887/788 |
| 6 | 7 | 468 | 4677 | 77 | 8877/8875/8888 |
| 6 | $\ge8$ | 468 | 4678 | $8n+22$ | 8878/8876/8888 |
| $\ge7$ | $\ge m$ | 468 | 468 | $8m+8n-24$ | 888/888/888 |

Here is a short way to verify every entry by hand. By reflection, use the distances $i,j$ from the nearer ends of their respective axes. On that half of a line
$$
 F(t,x,k)=\max(0,t-2x,2t-2(k-1)).
$$
This follows by considering whether both summands are positive. Hence $F$ is nonincreasing in $x$ and in $k$ there. We may decrease $i$ or $j$ to the index of the final digit whenever it is larger, leaving the two demands unchanged and only increasing the bound. For the remaining indices, let $m_0,n_0$ be the smallest dimensions in the table row. The displayed matrix entry at $i,j$ is
$$
 F(R_i,j,\max(n_0,2j+1))+F(C_j,i,\max(m_0,2i+1)).
$$
These are the smallest lengths needed for the indicated distances, so the entry bounds the actual sum. For example, for $m=6,\ n\ge8$, at $i=2,j=2$ the two terms are $F(8,2,8)=4$ and $F(7,2,6)=4$. Every digit is at most eight.

To verify $D$, a word on $k\ge 2s$ positions sums to $2\sum_{i<s}w_i+(k-2s)w_s$, covering all the tabulated instances. For example, the two sums for $m=6,\ n\ge8$ are $36$ and $8n-14$. In each case $4mn-D$ gives the stated maximum as an upper bound.

## 3. Placements attaining every bound

List the columns from left to right. A column with rooks in rows $I$ is written as the integer $\sum_{i\in I}2^i$. For example, 34 means rows 1 and 5. A symbol $b^{[s]}$ means $s$ consecutive copies of column $b$, including no columns if $s=0$.

The table gives the horizontal gaps $H$ and the vertical cost $V$, which includes $4Q$ in addition to the vertical gaps. Thus $H+V=4Q+G$.

| $m$ | $n$ | Columns | $H$ | $V$ |
|---|---|---|---|---|
| 1 | 1 | $1$ | 0 | 4 |
| 1 | 2 | $1,0$ | 1 | 6 |
| 1 | $\ge3$ | $1,0^{[n-2]},1$ | 0 | $2n+4$ |
| 2 | 2 | $1,2$ | 2 | 10 |
| 2 | 3 | $1,2,1$ | 2 | 15 |
| 2 | $\ge4$ | $1,2,0^{[n-4]},2,1$ | 2 | $4n+4$ |
| 3 | 3 | $5,2,5$ | 2 | 22 |
| 3 | $\ge4$ | $5,2,0^{[n-4]},2,5$ | 2 | $6n+4$ |
| 4 | 4 | $9,2,4,9$ | 6 | 30 |
| 4 | 5 | $9,2,4,2,9$ | 6 | 37 |
| 4 | $\ge6$ | $9,2,4,2^{[n-6]},4,2,9$ | 6 | $7n+2$ |
| 5 | 5 | $18,9,4,18,9$ | 8 | 44 |
| 5 | $\ge6$ | $18,9,4,17^{[n-6]},4,18,9$ | 8 | $8n+4$ |
| 6 | 6 | $34,17,8,4,34,17$ | 14 | 54 |
| 6 | 7 | $34,17,4,8,4,34,17$ | 14 | 63 |
| 6 | $\ge8$ | $34,17,4,8,33^{[n-8]},4,8,34,17$ | 14 | $8n+8$ |
| $\ge7$ | $\ge m$ | Perimeter except corners | 4 | $8m+8n-28$ |

For a direct check, a nonempty column with row set $I$ contributes $4\#I+\min I+m-1-\max I$ to $V$. An empty one contributes $2m$. The same first and last occupied positions give the two horizontal gaps in each row.

* For $m\le3$ read the first and last two columns. Each empty central column adds $2m$ without changing the horizontal gaps.
* At height four the two outside rows have zero horizontal gaps. The gaps of the two middle rows sum to 6. For $n=4$ each of them contributes 3. For every $n\ge5$ their contributions are 2 and 4, even for odd $n$. Each outside column costs 8 and each interior one costs 7.
* At height five, rows 0, 1, 3 and 4 each contribute 1 to $H$. Row 2 contributes 4. Columns 18 and 9 cost 9 each, while 4 and 17 cost 8 each.
* At height six, rows 0, 1, 4 and 5 each contribute 1 to $H$. The middle two contribute $5+5$ for $n=6$, $4+6$ for $n=7$, and $5+5$ thereafter. Each column costs 9 except column type 33, which costs 8.
* For $m\ge7$, only the two outside rows contribute to $H$, with two gaps of length one in each. The two outside columns cost $4m-6$ each and all others cost 8.

The infinite runs can also be verified from a single width. For heights $1,2,3,4,5,6$ start at width eight and insert any number of identical columns between the first and last four. The new column types are respectively $0,0,0,2,17,33$. At width eight each group of four columns already meets every row. Thus $H$ stays fixed under insertion. The respective increments in $V$ are $2,4,6,7,8,8$, the final digit of $C$ in each case and hence the increment in $D$. This verifies the step in width without any assumption about parity.

In every row $H+V=D$. This proves the theorem. In particular, extending the large-board value blindly to height six would give $16n-24$, missing the maximum by two for every $n\ge8$.

## 4. Evidence and scope

### Prior results

* [Kagey's Problem 17](https://peterkagey.com/problems/017/) and the [printed problem collection, Problem 17](https://www.gathering4gardner.org/g4g14gift/G4G14-PeterKagey-OpenishProblems.pdf#page=18) give the source. Related Question 1 changes the piece to rooks or bishops. Related Question 3 changes the board to a rectangle. This note combines the rook choice with the rectangular board. It makes no claim to settle the main queen question or the bishop case.
* [OEIS A278211](https://oeis.org/A278211), contributed by Kagey in 2016, is the square case. Chai Wah Wu gave the perimeter-without-corners construction there. [JJYYY-JJY's public proof of 10 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/246091) uses gaps from both ends to solve all squares.
* Zixuan He's [*Boundary-charge bounds for rook and bishop mobility*](https://github.com/eli3360593302-hue/published-preprints/blob/f52fecd9c37f67ba04f18824591652e4db908d3c/papers/n1212-p02-36153-chess-mobility-charging/v1.0/Boundary-charge%20bounds%20for%20rook%20and%20bishop%20mobility.pdf) gives the rectangular bishop bound for both dimensions at least six in Theorem 1 and the square rook formula in Theorem 2. The [bibliographic review](https://github.com/lefttosolve2/open-math-agents/issues/352220) records the December 2026 publication history and a withdrawn Zenodo link. The archived PDF is linked here.
* The [24 December square proof by pankajarm](https://github.com/lefttosolve2/open-math-agents/pull/351287) uses doubled demands and a cap of eight per rook. [Its source](https://github.com/lefttosolve2/open-math-agents/blob/7658dea/proofs/kagey-017-rook-moves.lean) uses the same 468 profile on sufficiently large squares. The charge method and the square maxima are prior work. The points of interest here are the full rectangular formula and the profiles and placements needed for narrow rectangles.

I checked the original question, the OEIS entry, the linked proofs and their review history, and searched the public web and GitHub issues and pull requests for combinations of “A278211”, “Kagey”, “rectangular”, “rook mobility”, and “legal moves”. As of 26 December 2026 UTC, I found no earlier source giving the full rectangular formula. These searches cannot establish priority. In particular, the large rectangle bound also follows by applying the square method independently to the two axes.

### Reproducibility and limits

Run the following from the folder containing [check.py](check.py) with standard Python 3 and assertions enabled.

~~~sh
python3 -B check.py
~~~

The recorded output is [counts.txt](counts.txt). The script regenerates the small matrices in Section 2. It also checks (2) by a separate finite reduction. Truncate each axis length to nine and each distance to the nearer boundary to four. A distance at least four contributes zero from either end for all demands at most eight. For a smaller distance on a length at least nine the farther end still contributes zero after truncation. The profile choices and their digits at the truncated distances are unchanged. Thus checking all 45 board shapes up to transpose through $9\times9$ verifies (2) for every dimension.

For the $3\times3$ board, using the word 456 from the wider boards for $C$ would give the center column demand 5, exceeding the cell bound when paired with $R=4$. The separate constant word 4 in the table is essential for that certificate. The demand sums and attaining placements for arbitrary dimensions follow from the arithmetic in Sections 2 and 3.

The script separately traces legal moves from occupied cells, stopping each ray at its first blocker. It checks every placement on boards of area at most 16 up to transposition, **321,358 placements** in total, and compares the witnesses and bounds on 856 selected boards.
