# Supplement

| File | Purpose | Run |
|---|---|---|
| `check_claims.py` | checks the numerical facts listed in Section 9 and Remark 4.5 | `python3 check_claims.py` (< 1 s, prints `ALL CHECKS PASSED`) |
| `h_minima.py` | exact least starts of H-words beginning with B, by 2-exponent | `python3 h_minima.py 60 > out.tsv` (about 15 s) |
| `h_minima_60.tsv` | expected output of `h_minima.py 60`; columns: p, r_min, log2(r_min)/p, (p − log2 r_min)/#B, #B, word | `diff out.tsv h_minima_60.tsv` must be empty |
| `make_figure.py` | draws `figure-1.png` from `h_minima_60.tsv` | `python3 make_figure.py` (needs matplotlib) |
| `figure-1.png` | Figure 1 of the manuscript | |

Python 3.8 or later; only `make_figure.py` needs a third-party package (matplotlib). No randomness except the fixed seed 1 in `check_claims.py`. Lean sources: public repository `konan108/collatz-h-lean`, branch `paper/rcf-v1`. License: Apache 2.0.
