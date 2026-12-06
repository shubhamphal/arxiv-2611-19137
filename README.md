# arxiv-2611-19137

Classification-free Lean 4 formalization resolving Question 1, Conjecture 4.46(1)-(2), and Conjecture 4.69(1)-(2) of Elizabeth Milicevic, Petra Schwer, and Anne Thomas, *Intervals in affine Bruhat order* ([arXiv:2611.19137](https://arxiv.org/abs/2611.19137), November 14, 2026), across every finite irreducible reduced crystallographic root system.

## Main results

- **Quantum Bruhat weights and sharp simple-root pairing bound** (`qbg_shortest_path_weight_and_refl`, `qbg_weight_simple_pairing_le`): establishes uniqueness and coroot-dominance minimality of the shortest-path weight `wt(u -> v)` and reflection product `pr(u -> v)` in `QBG(Phi)`, together with the dichotomy `wt(u s_s -> v) in {wt(u -> v), wt(u -> v) + alpha_s^v}` and pairing bound `<alpha_s, wt(u -> v)> <= 1_{l(v) < l(v s_s)} - 1_{wt(u s_s -> v) = wt(u -> v) + alpha_s^v}` whenever `l(u) < l(u s_s)`.
- **Conjecture 4.46(1) and Question 1** (`lower_corner_length_positive_and_extLength`, `conjecture_4_46_part1`, `lower_corners_pairwise_distinct_iff`): proves `1 in LP(x'_u)`, `l(x'_u) + d(u -> u') = l(x')`, and extended affine Bruhat covering chains `x'_{u_0} <. ... <. x'_{u_k}` along every shortest path to `u' = pi^{opp}(lam')` for every coweight `lam' in Q^v`, and proves that the `|W_0|` lower corners `{lam'_u : u in W_0}` are pairwise distinct if and only if `<alpha, lam'> not in {0, 1}` for all positive roots `alpha`.
- **Conjecture 4.46(2) and Conjecture 4.69(1)-(2)** (`lower_corner_iwahori_monotone`, `lower_corner_iwahori_covers_of_shrunkenRegular`, `lower_corner_rank_ge_two_coroot_counterexample`, `conjecture_4_46_part2_iff_rank_one`, `lower_corner_regular_coroot_counterexample`, `upper_corner_rank_ge_two_coroot_counterexample`, `conjecture_4_69_part1_iff_rank_one`, `conjecture_4_69_part2_iff_rank_one`): proves unconditional weak Iwahori monotonicity and shrunken-regular strict Iwahori covers for lower corners, proves that unrestricted Conjecture 4.46(2), Conjecture 4.69(1), and Conjecture 4.69(2) each hold if and only if `|Delta| = 1` via explicit coroot-lattice counterexamples in every rank `>= 2`, and records the type `A_2` regular simple-coroot failure of Conjecture 4.46(2).

## Repository layout

- `Arxiv261119137.lean` -- self-contained definitions and complete proofs of all 13 exported theorems, importing only `Mathlib.LinearAlgebra.RootSystem.Base`.
- `Challenge.lean` and `Solution.lean` -- statement and solution entrypoints checked by `comparator.json`.
- `paper/arxiv_2611_19137.tex` and `paper/arxiv_2611_19137.pdf` -- companion exposition with line-anchored declaration summary.
- `formalization.yaml` -- [Palomar](https://submit.palomar-registry.org/) `v0.4` metadata record.

## Verification

Toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see `lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

## License

Apache License 2.0 (see `LICENSE`).
