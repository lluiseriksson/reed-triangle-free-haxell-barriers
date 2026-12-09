# Exact $\Delta = 6 \to 7$ Meloux--Haxell Phase Transitions, Sharp $3$-Partite Independent-Transversal Ceilings, Minimal Szabó--Tardos Obstructions, and Strengthened Reed Bounds for Triangle-Free Graphs

Machine-checked **Lean 4.36.0 (`Init`-only, zero `sorry`, zero `Classical.choice`, zero `Mathlib`)**, **AST-pure zero-float exact-$\mathbb{Q}/\mathbb{Z}$ (`16/16` SHA-256 certificates `C01–C16`)**, **`68/68` adversarial `pytest` checks (`Glucose4` + `RC2`)**, and reproducible LaTeX monograph resolving structural phase barriers around Reed's $\omega, \Delta, \chi$ conjecture ($\omega = 2, \Delta = 6 \to 7$).

## Main Results

1. **Universal 3-Partite Independent-Transversal & Complement Minimum-Degree Dichotomy (`p^*(3, d) = d + 1`):**
   - Constructive `Init`-only algebraic proof of the product floor `x * y - p = (p - x)(p - y) + p(x + y - p - 1) >= 0`, edge-disjointness bounds, and explicit unbalanced `C_5`-blowup witnesses hitting `delta = p` across all `p = 2k`.
   - Exhaustive `Glucose4` SAT certification establishing `p^*(3, d) = d + 1` for all `d = 1..7` (strictly tighter than Haxell's `2d` threshold) directly inside `tests/test_reed_barriers.py`.
2. **Minimal Szabó--Tardos `(d, 2d - 1)` Obstruction Ladder & Edge Criticality:**
   - Exact constructive/SAT-minimal `d`-regular bipartite witnesses (`2d` parts of size `2d - 1`, `2d - 1` disjoint `K_{d,d}` components):
     - `d = 1`: `K_2` (`2` vertices, `1` edge, `m = 2`)
     - `d = 2`: `3 * K_{2,2}` (`12` vertices, `12` edges, `m = 4`, `12/12` edge-critical; `m <= 3` UNSAT)
     - `d = 3, p = 4` (`Delta = 7` punctured-`C_5` regime): `2 * K_{3,3} + K_{2,2}` (`16` vertices, `22` edges, `m = 4`, `22/22` edge-critical; `m <= 3` UNSAT)
     - `d = 3, p = 5`: `5 * K_{3,3}` (`30` vertices, `45` edges, `m <= 6`, `45/45` edge-critical; `m = 4` UNSAT certified in SAT, `m = 5` open; proved both algebraically in Lean 4 and via exhaustive `5^6 = 15,625` check).
3. **Exact `Delta = 6 -> 7` Meloux Decomposition Phase Transition on Goedgebeur's `G_24` & Bridged `G_48`:**
   - Generalized Meloux cycle-contact inequality `deg_A(s) + deg_B(s) + M <= Delta(G)` forcing `M <= Delta - 4` (`M <= 2` at `Delta = 6` vs `M <= 3` at `Delta = 7`, requiring odd girth `>= 7` / `|P_i| >= 6`).
   - Exact analysis of Goedgebeur's 24-vertex 7-regular 5-chromatic triangle-free graph `G_24` (`chi = 5`, `alpha = 7`, exact `chi_f = 24/7`, `MaxOrder = 23`, per-hole minima `E(A)+E(B) in {17, 18}` with global `min_h = 17` certified by `RC2`, `16/84` non-5-critical vs `68/84` critical edges).
   - Construction of connected 7-regular triangle-free 5-chromatic `G_48` (`H = G_24 - (5, 10)` duplicated and bridged across `(5, 29)` and `(10, 34)`): `MaxOrder = 46`, `H_24` all-24-holes `min E = 17` forcing global `(max |A|+|B|, min E)`-optimal `E = 34`, admitting an optimal pair (`U = {5, 29}`, `#{deg_int >= 2} = 26`) with internal edge `(5, 29)` and `deg_A = 3, deg_B = 3, deg_U = 1`, **unconditionally refuting the universal form of Meloux's Lemma 3 (`degIn_holes = 0` for all order-edge optimal pairs) at `Delta = 7`**.
4. **Strengthened Goedgebeur--Meloux Bound `n(6) >= 33` & Fractional Reed Sandwich:**
   - Combining Meloux's `Delta <= 6, omega = 2 => chi <= 5` (`PALOMAR-2026-12-09-000009`) with Goedgebeur's Claim `obs:larger_orders` (`arXiv:1707.07581`) unconditionally eliminates `(6, 32)` graphs (`n(6) >= 33`), forces `Delta = 7` on any `(6, 33)` graph, and leaves `(5, 25, <= 7)` upon deleting a degree-7 closed neighborhood `N[v]`.
   - Pure integer Moore identity `A^2 + A - 6I = J` proving `alpha(HoSi) <= 15` without eigenvalues, plus exact rational `chi_f` primal/dual LP duality across `C_5 (5/2)`, `Petersen (5/2)`, `Grotzsch (29/10)`, `Chvatal (3)`, `Clebsch (16/5)`, `HoSi (10/3)`, and `G_24 (24/7)`.

## Verification & Reproduction

```bash
# 1. Lean 4.36.0 (-DwarningAsError=true, Init-only, 0 sorry, 0 Classical.choice)
cd lean && lake build && lake env lean ReedBarriers/AuditAxioms.lean

# 2. AST-pure zero-float exact-Q verifier (16/16 SHA-256 certificates C01-C16)
python verify_reed_barriers.py

# 3. 68 adversarial SAT/MaxSAT tests
pytest -q tests/test_reed_barriers.py

# 4. Publication figures & LaTeX PDF
python scripts/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode -halt-on-error reed_triangle_free_haxell_barriers.tex
```
