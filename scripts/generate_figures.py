#!/usr/bin/env python3
"""Generate 3 publication-quality 300-DPI figures for reed-triangle-free-haxell-barriers."""

import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FIG_DIR = os.path.join(ROOT, "figures")
CERTS_DIR = os.path.join(ROOT, "data", "certs")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})

def load_cert(cid):
    with open(os.path.join(CERTS_DIR, f"{cid}.json"), "r", encoding="utf-8") as f:
        return json.load(f)

def fig1():
    c01 = load_cert("C01")
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))
    # Panel A: 3-part Sharp Threshold p*(3, d) = d + 1 vs Haxell 2d
    ds = [row["d"] for row in c01["m3_sat_ladder"]]
    p_fail = [row["p_fail"] for row in c01["m3_sat_ladder"]]
    p_pass = [row["p_pass"] for row in c01["m3_sat_ladder"]]
    haxell = [2 * d for d in ds]
    ax1.plot(ds, haxell, "--s", color="#d62728", lw=2, ms=5, label=r"Haxell general bound $p = 2d$")
    ax1.plot(ds, p_pass, "-o", color="#1f77b4", lw=2.2, ms=6, label=r"$m=3$ SAT UNSAT threshold $p^*(3,d)=d+1$")
    ax1.fill_between(ds, 0, p_fail, color="#ff9896", alpha=0.35, label=r"No-IT witnesses exist ($p \leq d$)")
    ax1.fill_between(ds, p_pass, haxell, color="#aec7e8", alpha=0.30, label=r"$m=3$ IT gap ($d+1 \leq p < 2d$)")
    ax1.set_title(r"(a) Three-Part Independent Transversal Threshold ($m=3$)")
    ax1.set_xlabel(r"Maximum degree $d = \Delta(H)$")
    ax1.set_ylabel(r"Part size $p = |P_i|$")
    ax1.set_xticks(ds)
    ax1.set_ylim(0, 15.5)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True)

    # Panel B: Szabo-Tardos Obstruction Ladder (n = 2d(2d-1) vertices, m = 2d parts)
    d_vals = [1, 2, 3, 4]
    parts_min = [2 * d for d in d_vals]
    verts_kdd = [2 * d * (2 * d - 1) for d in d_vals]
    edges_kdd = [d * d * (2 * d - 1) for d in d_vals]
    x = np.arange(len(d_vals))
    w = 0.35
    b1 = ax2.bar(x - w/2, verts_kdd, width=w, color="#2ca02c", label=r"Vertices $n = 2d(2d-1)$")
    b2 = ax2.bar(x + w/2, edges_kdd, width=w, color="#9467bd", label=r"Edges $e = d^2(2d-1)$")
    for bar, val in zip(b1, verts_kdd):
        ax2.text(bar.get_x() + bar.get_width()/2, val + 2.5, str(val), ha="center", va="bottom", fontsize=8)
    for bar, val in zip(b2, edges_kdd):
        ax2.text(bar.get_x() + bar.get_width()/2, val + 2.5, str(val), ha="center", va="bottom", fontsize=8)
    ax2.annotate("SAT-pruned: 30v, 45e\n(45/45 critical, m<=6)", xy=(2, 45), xytext=(1.05, 88),
                 arrowprops=dict(arrowstyle="->", color="black", lw=1.0), fontsize=8.2,
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fff8dc", ec="#888"))
    ax2.set_title(r"(b) Szabó–Tardos $d$-Regular Obstructions ($|P_i|=2d-1$)", fontsize=10.5)
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"d={d}\n(p={2*d-1}, m={2*d})" for d in d_vals])
    ax2.set_ylabel("Count")
    ax2.set_ylim(0, 128)
    ax2.grid(True, axis="y", ls=":", alpha=0.5)
    ax2.legend(loc="upper left", frameon=True)

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "fig1_three_part_and_szabo_tardos.png"))
    plt.close(fig)

def fig2():
    c11 = load_cert("C11")["table"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))
    # Panel A: Meloux Contact Ceiling & Odd-Girth Margin vs Delta
    deltas = [r["delta"] for r in c11]
    hax_req = [r["haxell_part_req"] for r in c11]
    part4 = [4 for _ in deltas]
    ax1.plot(deltas, hax_req, "-o", color="#d62728", lw=2.2, ms=6, label=r"Haxell requirement $2(\Delta - 4)$")
    ax1.plot(deltas, part4, "--^", color="#1f77b4", lw=2.0, ms=6, label=r"Punctured $C_5$ size $|P_i| = 4$")
    ax1.fill_between(deltas, part4, hax_req, where=[h >= 4 for h in hax_req], color="#ff9896", alpha=0.35, label=r"Haxell deficit at $\Delta \geq 7$")
    ax1.axvline(6, color="#2ca02c", ls=":", lw=1.6)
    ax1.text(6.08, 7.3, r"Meloux tight at $\Delta=6$" "\n" r"($M \leq 2,\ |P_i|=4$)", fontsize=8.3, color="#1a6b1a",
             bbox=dict(boxstyle="round,pad=0.2", fc="#f4fff4", ec="#2ca02c", alpha=0.9))
    ax1.annotate(r"$\Delta=7$ break: deficit $-2$" "\n" r"(needs $C_5$-free, $|P_i|\geq 6$)", xy=(7, 6), xytext=(7.3, 8.7),
                 arrowprops=dict(arrowstyle="->", color="black"), fontsize=8.2,
                 bbox=dict(boxstyle="round,pad=0.25", fc="#fff8dc", ec="#888"))
    ax1.set_title(r"(a) Meloux $\Delta - 4$ Cycle-Contact & Odd-Girth Threshold")
    ax1.set_xlabel(r"Maximum degree $\Delta(G)$")
    ax1.set_ylabel(r"Part size / Haxell threshold")
    ax1.set_xticks(deltas)
    ax1.set_ylim(1, 13.5)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True)

    # Panel B: Degree-budget comparison in Optimal(A, B) at Delta=6 vs G24 & G48 (Delta=7)
    cats = ["Meloux\n" r"($\Delta=6$)", r"$G_{24}$ $h=5$" "\n" r"($\Delta=7$)", r"$H_{24}$ $h=5$" "\n" r"($\deg=6$)", r"$G_{48}$ $U=\{5,29\}$" "\n" r"($\Delta=7$)"]
    dA = [3, 3, 3, 3]
    dB = [3, 4, 3, 3]
    dU = [0, 0, 0, 1]
    x = np.arange(len(cats))
    ax2.bar(x, dA, width=0.52, color="#1f77b4", label=r"$\deg_A(h)$ (bipartite block $A$)")
    ax2.bar(x, dB, width=0.52, bottom=dA, color="#ff7f0e", label=r"$\deg_B(h)$ (bipartite block $B$)")
    ax2.bar(x, dU, width=0.52, bottom=[a+b for a,b in zip(dA,dB)], color="#d62728", label=r"$\deg_U(h)$ (internal hole edge $(5,29)$)")
    ax2.axhline(6, color="#2ca02c", ls="--", lw=1.3, label=r"$\Delta=6$ Lemma 3 saturation ($\deg_U=0$)")
    ax2.text(3, 7.15, r"$\deg_U=1$ breaks Lemma 3", ha="center", fontsize=8.3, color="#a00000", fontweight="bold")
    ax2.set_title(r"(b) Hole Degree Decomposition Across $\Delta=6 \to 7$")
    ax2.set_xticks(x)
    ax2.set_xticklabels(cats, fontsize=8.5)
    ax2.set_ylabel("Incident edges at hole vertex $h$")
    ax2.set_ylim(0, 8.5)
    ax2.grid(True, axis="y", ls=":", alpha=0.5)
    ax2.legend(loc="lower right", frameon=True)

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "fig2_meloux_g24_g48_phase_transition.png"))
    plt.close(fig)

def fig3():
    c15 = load_cert("C15")["rows"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.2))
    names = [r["name"] for r in c15]
    chif = [eval(r["chi_f"]) for r in c15]
    reed_f = [eval(r["reed_frac"]) for r in c15]
    chi = [r["chi"] for r in c15]
    reed_c = [(r["delta"] + 4) // 2 for r in c15]

    x = np.arange(len(names))
    ax1.plot(x, chif, "-o", color="#1f77b4", lw=2, ms=6, label=r"Exact fractional chromatic $\chi_f(G)$")
    ax1.plot(x, reed_f, "--s", color="#2ca02c", lw=2, ms=5, label=r"Fractional Reed $(\Delta+3)/2$")
    ax1.plot(x, chi, "-D", color="#d62728", lw=2, ms=6, label=r"Chromatic number $\chi(G)$")
    ax1.plot(x, reed_c, ":^", color="#9467bd", lw=2, ms=6, label=r"Integer Reed $\lceil (\Delta+3)/2 \rceil$")
    ax1.set_title(r"(a) Exact Fractional vs. Integer Reed Ladder ($\omega=2$)")
    ax1.set_xticks(x)
    ax1.set_xticklabels(names, rotation=20, ha="right")
    ax1.set_ylabel("Chromatic Value / Bound")
    ax1.set_ylim(2.0, 5.7)
    ax1.grid(True, ls=":", alpha=0.5)
    ax1.legend(loc="upper left", frameon=True, fontsize=8)

    # Panel B: Slack comparison & n(6) >= 33 reduction
    slacks = [eval(r["slack"]) for r in c15]
    int_gap = [c - f for c, f in zip(chi, chif)]
    w = 0.35
    ax2.bar(x - w/2, slacks, width=w, color="#2ca02c", label=r"Fractional Reed slack $(\Delta+3)/2 - \chi_f$")
    ax2.bar(x + w/2, int_gap, width=w, color="#ff7f0e", label=r"Integrality gap $\chi - \chi_f$")
    ax2.annotate(r"$G_{24}$: $\chi - \chi_f = 11/7 \approx 1.571$" "\n" r"($\alpha=7,\ \chi_f=24/7,\ \chi=5$)",
                 xy=(5.17, 11/7), xytext=(2.2, 1.38), arrowprops=dict(arrowstyle="->", color="black"),
                 fontsize=8.0, bbox=dict(boxstyle="round,pad=0.25", fc="#fff8dc", ec="#888"))
    ax2.set_title(r"(b) Fractional Slack and Integrality Gap Across Benchmarks")
    ax2.set_xticks(x)
    ax2.set_xticklabels(names, rotation=20, ha="right")
    ax2.set_ylabel("Exact Gap")
    ax2.set_ylim(0, 2.08)
    ax2.grid(True, axis="y", ls=":", alpha=0.5)
    ax2.legend(loc="upper left", frameon=True, fontsize=8)

    plt.tight_layout()
    plt.savefig(os.path.join(FIG_DIR, "fig3_fractional_reed_lovasz_ladder.png"))
    plt.close(fig)

if __name__ == "__main__":
    fig1()
    fig2()
    fig3()
    print("FIGURES_OK: generated 3 PNGs cleanly.")
