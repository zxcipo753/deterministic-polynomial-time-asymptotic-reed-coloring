# Deterministic polynomial-time coloring for Reed's conjecture up to the midpoint

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu  
December 12, 2026 · Release 1.0.0 · MIT license

[Repository](https://github.com/zxcipo753/deterministic-polynomial-time-asymptotic-reed-coloring) · [Manuscript](main.tex) · [Reference implementation](verify_algo_reed_half.py)

## Coloring from the graph alone

For a nonempty finite simple graph $G$ on $n$ vertices, put $D=\Delta(G)+1$ and $W=\omega(G)$. The algorithm constructs a proper coloring using at most

$$
F_D(W)=\min\left\{D,\left\lceil\frac{D+W}{2}\right\rceil+
256\lceil\log_2 D\rceil\lceil D^{3/4}\rceil\right\}
$$

colors. It takes only $G$ as input. The empty graph receives the empty coloring. The deterministic and Las Vegas algorithms have conservative random-access bit bounds of $O((n+1)^{40})$ and expected $O((n+1)^{16})$, respectively.

For $1\le K\le D$, the palette search returns a coloring within $K$ or a clique $C$ with $F_D(|C|)>K$. The clique certifies that the requested budget is below the guarantee. The graph may still be $K$-colorable. Starting at $F_D(1)$ and updating the budget to $F_D(|C|)$ after each certificate takes at most $D$ attempts.

## Usage

Python 3.8 or newer and the standard library suffice. Run this example from the repository directory.

~~~python
from random import SystemRandom
from verify_algo_reed_half import graph, solve, candidate

G = graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
coloring = solve(G)
random_coloring = solve(G, rng=SystemRandom())
answer = candidate(G, 2)
print(coloring, random_coloring)
print(answer.kind, answer.value)
~~~

Vertices are numbered from zero. `solve` returns a tuple of positive color labels in vertex order. `candidate` returns a named pair. Its `kind` is `"colour"` for a coloring tuple or `"clique"` for a tuple of vertices. On this five-cycle, the budget of two gives a singleton certificate because $F_3(1)=3$.

## Repository contents

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Self-contained proofs, pseudocode, bit complexity and finite test results |
| [verify_algo_reed_half.py](verify_algo_reed_half.py) | Both algorithms and the standalone test driver |
| [CITATION.cff](CITATION.cff) | Citation metadata |
| [.zenodo.json](.zenodo.json) | Preprint metadata |

`Flow` routes packets, rebuilds prefixes and searches for augmentations or cliques. `Round` tests ordered proposals and evaluates the three prefix products. `witnesses`, `potential` and `deterministic_table` construct the finite resampling table.

## Reproducing the finite checks

~~~sh
python3 -W error -I -B verify_algo_reed_half.py
python3 -O verify_algo_reed_half.py
~~~

Both commands should end with `PASS`. The recorded runs produced identical standard output with SHA-256 `b42df70a4406e2c31e1d14b3c6397c88ac36c0101df7c2272b3e121e8d546917`.

The driver covers all 1,099 labeled graphs of orders one through five, 4,952 parameter pairs, 1,024 short resampling logs, 108 exact conditional-mean checks and seven negative controls. It projects terminal path masses back to the routing layers and checks edge capacities and event locality.

The theorem parameters select the greedy branch on the small examples. Six bounded trials use smaller palettes to exercise the other routines. The deterministic trial checks all 64 outcomes and fills 36 cells. This optional enumeration is capped at $n^2$ outcomes. The general algorithm uses the analytic estimator in Lemma 7. Section 11 of the manuscript gives the coverage and trial tables.

## License

MIT
