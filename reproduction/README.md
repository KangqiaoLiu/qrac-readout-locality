# Reproducing the numerical results and figures

From the repository root directory, run the commands below. The numerical verification uses only the Python standard library (Python 3.9+); the four vector figures are compiled directly from their standalone TikZ/PGFPlots sources using `pdflatex`.

```sh
python3 reproduction/rac.py
python3 reproduction/verify_two_probes.py
for fig in architecture hamming noise_and_window storage; do
  (cd manuscript/figures && pdflatex -interaction=nonstopmode "${fig}.tex")
done
```

| File | Contents |
| --- | --- |
| `reproduction/rac.py` | Hamming encoders under private and shared randomness, coordinate-by-coordinate readout, finite enumeration at $(6,4)$, $(7,4)$, $(15,11)$, and $(511,502)$, Pauli-weight-one exact optima, entropy inversion, and independent bit-flip thresholds. |
| `reproduction/antv_points.csv` | The six finite-blocklength ANTV achievability certificates plotted in Fig. 3(b) and listed in Table I. |
| `reproduction/hamming.csv` | Private, shared, and square-root worst-case bit errors for one copy of each nonzero column and $2 \le k \le 32$ check bits (Fig. 2(b)). |
| `reproduction/rate_limits.csv` | Fixed-rate Nayak entropy limit $p_{\mathrm N}(r)$, square-root curve $p_{\mathrm{sq}}(r)$ (Fig. 3(b)). |
| `reproduction/readout_noise.csv` | Bare-memory success for the cyclic ($w_{\max}=3$) and systematic ($w_{\max}=255$) representations of the $(511,502)$ code (Fig. 3(a)). |
| `reproduction/verification.json` | Exact finite-code verification output, including the worked seven-bit example, $(15,11)$ and $(511,502)$ cyclic trinomial checks, weighted distances, bare-memory noise crossings, and the logarithmic threshold $\alpha_*$. |
| `manuscript/figures/architecture.tex` | Standalone TikZ source for Fig. 1 (single-qubit readout, the two-read graph code, and logarithmic-storage thresholds). |
| `manuscript/figures/hamming.tex` | Standalone TikZ/PGFPlots source for Fig. 2 (seven-bit correction geometry and Hamming-family errors). |
| `manuscript/figures/noise_and_window.tex` | Standalone TikZ/PGFPlots source for Fig. 3 (bare-memory noise threshold and fixed-rate violation window). |
| `manuscript/figures/storage.tex` | Standalone TikZ/PGFPlots source for Fig. 4 (three-bit even-parity polytope and logarithmic-storage scaling bounds). |

## Verification notes

- At $(7,4)$ and $(6,4)$, `rac.py` enumerates all binary inputs and checks exact rational worst-case errors under both private and shared randomness, plus minimum weighted distances at lengths $6$, $7$, and $15$.
- At $(15,11)$ with $g(z)=1+z+z^4$, `rac.py` verifies all $15$ nonzero syndromes, the weight distribution $\{1:4, 2:4, 3:7\}$, and the shared-randomness success probability $15/16$ against the exact Pauli-weight-one optimum $p_{\mathrm{avg},1}^*(15,11)$ and $p_{\mathrm{sq}}(11/15)$.
- At $(511,502)$ with $g(z)=1+z^4+z^9$, `rac.py` verifies all $511$ nonzero syndromes ($256$ disjoint allowed corrections covering every coordinate once), all $502$ quotient basis vectors, exact equivalence between cyclic and systematic decoding before noise, and the $85$-fold bare-memory bit-flip threshold ratio.

## Graph-cut two-read witness
Run `python3 reproduction/verify_two_probes.py`. The manuscript example is the second graph printed. The script compares exact subset dynamic programming with a breadth-first search over the same 8192 syndromes, and prints the rational success and positive squared-bias gap. The first printed graph is an independent alternative.
