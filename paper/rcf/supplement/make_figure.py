# Figure 1: log2(r_min(p))/p against p from h_minima_60.tsv.  Usage: python3 make_figure.py
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
rows = [l.split() for l in open("h_minima_60.tsv") if l.strip()]
P = [int(r[0]) for r in rows if int(r[0]) >= 5]
R = [math.log2(int(r[1])) / int(r[0]) for r in rows if int(r[0]) >= 5]
rho = 1.324717957244746
fig, ax = plt.subplots(figsize=(6.4, 3.6), dpi=150)
ax.plot(P, R, marker="o", ms=3, lw=1, color="#1f5fa8", label=r"$\log_2 r_{\min}(p)/p$ (exact)")
ax.axhline(1 - math.log2(rho), color="#b04a1c", ls="--", lw=1, label=r"random-residue model $1-\log_2\rho\approx0.594$")
ax.set_xlabel("2-exponent $p$ of the word")
ax.set_ylabel(r"$\log_2 r_{\min}(p)\,/\,p$")
ax.set_ylim(0.3, 1.05)
ax.grid(alpha=0.3)
ax.legend(frameon=False, fontsize=8, loc="lower right")
fig.tight_layout()
fig.savefig("figure-1.png")
