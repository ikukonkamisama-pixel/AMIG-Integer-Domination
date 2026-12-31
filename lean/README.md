# Integer domination of Cartesian products with forbidden bicliques
Lean 4.24.0 and mathlib v4.24.0. Extract into an empty subdirectory of a Lake project with that mathlib version already built. Run `lake env bash verify.sh` from the extracted directory. With the mathlib and dependency search paths already set, run `bash verify.sh`. The archive omits Lean, mathlib and compiled objects. See the verification directory for the build log and selected axiom reports. The manuscript appendix lists the scope of the formalization.

## Extension to noncoprime parameters
Let r=s=d+1, k=2t, g=gcd(d,t), h=d/g, N=n−d. Assume d,t are positive, n≥threshold (d+1) (d+1) (2*t), N≥256d³.
- Blocks.lean uses the odd-indexed labels with residue modulus 2h and supplies at least g neighbors in each of h classes under a total degree cap of d.
- Panels.lean assigns a row to g center labels and verifies the mass bound and the pointwise closed-neighborhood inequalities.
- BlockResult.lean proves blockAttain for 2h dividing N and oddGcdCriterion for odd g. The latter is an equivalence for attainment at kN. It does not supply the one-unit construction when attainment fails.

For even g and odd N/h the general construction in the paper still relies on switches. This package does not certify the entire manuscript. For exact formal hypotheses consult the Lean statements, especially the functions threshold, cutOff and startK.
