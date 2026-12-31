# AMIG · Integer domination of Cartesian products with forbidden bicliques

**Research manuscript · Partial Lean 4 formalization · January 2027**

[Read the paper](paper/AMIG_Domination.pdf) · [LaTeX source](paper/AMIG_Domination.tex) · [Lean proofs](lean/) · [Verification log](verification/build.log) · [Related work](REFERENCES.md)

Fix two graph orders and forbid a complete bipartite subgraph in both factors. How small can the integer domination number of their Cartesian product be? The manuscript studies exact values, the arithmetic corrections to the leading term, and how large the orders must be for the formulas to hold.

## A fully formalized case

Let $M(n,m;k)$ minimize the integer $k$-domination number over pairs of $K_{3,3}$-free graphs of orders $n$ and $m$. Each vertex receives an integer weight from 0 to $k$, and each closed neighborhood must have total weight at least $k$. For $k\ge 2$ and $m\ge n$ above the explicit cutoff in [CompleteThree.lean](lean/CompleteThree.lean), set $B=k(n-2)$.

| Orders | Minimum |
| --- | --- |
| Equal, with $k$ divisible by 4 | $B$ |
| Equal, with $k$ even and $n-2$ divisible by 4 | $B$ |
| All other equal orders | $B+1$ |
| Unequal orders | $\min(kn,B+m-n+1)$ |

For example, with demand 6 the correction at equal orders vanishes exactly when $n\equiv 2\pmod 4$. The least simultaneous onset grows quadratically with demand.

## What Lean checks

- [CompleteThree.lean](lean/CompleteThree.lean) proves the formula above and bounds the least onset.
- [SharpLower.lean](lean/SharpLower.lean) and [Period.lean](lean/Period.lean) prove lower bounds and divisibility conditions for balanced forbidden bicliques.
- [BlockResult.lean](lean/BlockResult.lean) gives explicit attaining matrices and an equivalence when the relevant greatest common divisor is odd.
- [Uniform.lean](lean/Uniform.lean) and [AllOrders.lean](lean/AllOrders.lean) cover further parameter ranges.

The general switching argument, circular construction, and parts of the one-center and parity classifications remain outside the formalization. See Appendix A for the scope and the Lean statements for the precise hypotheses. The manuscript has not been peer reviewed. AI tools contributed substantially to the mathematics, writing and Lean code. Independent checks and counterexamples are welcome.

## Reproduce the build

With Git, Bash and Lean's elan toolchain manager installed, run from the repository root.

```bash
lake update
lake exe cache get
lake env bash lean/verify.sh
```

The toolchain and mathlib are pinned to v4.24.0. The first setup needs network access. With the same mathlib already built and its dependencies on LEAN_PATH, run `bash lean/verify.sh` directly. The script checks 30 modules in dependency order, treats warnings as errors and prints selected axiom dependencies. A successful run ends in `exit=0`.

To rebuild the manuscript with a full TeX Live installation, run the following twice from the paper directory.

```bash
pdflatex -halt-on-error AMIG_Domination.tex
```

## Citation and reuse

Cite the manuscript title, the AMIG project, the repository URL and the exact commit or release used. No open-source license has been selected. The linked publications and software dependencies retain their own terms.

## License

- Lean 4 formalization and software: Apache License 2.0.
- Research manuscript and LaTeX source: CC BY 4.0.

The manuscript is excluded from the root Apache 2.0 license.
Third-party materials retain their original licenses.
