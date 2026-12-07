# lean4-complexity-adjudicator

[![Lean 4.15.0](https://img.shields.io/badge/Lean-v4.15.0-blue)](./lean/PvsNPMathlib.lean) [![Mathlib v4.15.0](https://img.shields.io/badge/Mathlib-v4.15.0-purple)](./lean/PvsNPMathlib.lean) [![Zero Sorrys](https://img.shields.io/badge/sorry-0-brightgreen)](./lean/PvsNPMathlib.lean) [![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](./LICENSE)

This repository formalizes polynomial-time computation and SAT in Lean 4. It includes an explicit machine composition proof, a CNF encoding and a verified certificate checker, Tseitin clause-count bounds, parity results, and counterexamples to proposed shortcut lemmas. P versus NP remains open.

1. **Complexity and SAT** (`ComplexitySAT`). Binary-language definitions of P and NP, polynomial-time composition and reductions, CNF decision and verification, and a proof that the encoded CNF satisfiability language is in NP.
2. **Mathlib adjudication** (`PvsNPMathlib`). Satisfiability gadgets, Tseitin clause lists, parity results, and algebraic counterexamples.
3. **Core adjudication** (`PvsNPAdjudication`). A standalone Lean development of related results using the standard library. The [LaTeX manuscript](./latex/p_vs_np_adjudication.tex) describes the adjudication results.
4. **Proof Complexity** (`PvsNPProofComplexity`, `PNP-10`..`PNP-12`). Soundness of Resolution, Reverse Unit Propagation (RUP), and Extended Resolution (OR/XOR extension rules); Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ unsatisfiability and its $\Omega(n)$ Resolution width lower bound; and the Ben-Sasson–Wigderson tree-like Resolution size–width tradeoff.
5. **Circuit, Polynomial & DNF Lower Bounds** (`PvsNPCircuitLowerBounds`, `PNP-13`..`PNP-15`). Shannon's counting lower bound for fan-in-2 Boolean circuits, exact 50%-error orthogonality of degree-$< n$ real polynomials against $n$-bit Parity, and the $2^{n-1}$ DNF size lower bound for `PARITY_n`.
6. **Complexity Meta-Barriers** (`PvsNPBarriers`, `PNP-16`..`PNP-18`). The Razborov–Rudich Natural Proofs pseudorandom-function barrier, the Baker–Gill–Solovay oracle relativization barrier (stratified collapse and diagonalization separation against countable polynomial-depth oracle trees), and the Aaronson–Wigderson multilinear extension and finite-alphabet algebrization obstruction.

---

## Formalizing Complexity & SAT Reductions in Lean 4

Import `ComplexitySAT` for a finite multi-stack Turing machine development on Mathlib v4.15.0. The library uses Mathlib’s existing `Turing.FinTM2` and `Turing.TM2ComputableInPolyTime` model. It defines P and NP for languages over binary strings.

| Module | Checked results |
| :--- | :--- |
| [Classes](lean/ComplexitySAT/Classes.lean) | Identity encoding of bitstrings, injective instance/certificate pairing, and equivalence of `PNeqNP` with `¬ PEqNP`. |
| [MachineBounds](lean/ComplexitySAT/MachineBounds.lean) and [Composition](lean/ComplexitySAT/Composition.lean) | A polynomial output-length bound, an explicit composite machine for functions composed through a bitstring intermediate, and backward closure of P under polynomial-time many-one reductions. |
| [CNF](lean/ComplexitySAT/CNF.lean) | CNF encoding and decoding, equivalence of Boolean evaluation and satisfaction, a linear certificate-length bound, and correctness of an exhaustive SAT decider. The certificate lemmas check a given assignment against the encoded formula. |
| [SATVerifier](lean/ComplexitySAT/SATVerifier.lean) | A five-stack CNF verifier with a `6n + 7` step bound for paired input length `n`, and a proof that the encoded CNF satisfiability language belongs to NP. |
| [Fragments](lean/ComplexitySAT/Fragments.lean) | Syntactic 2-CNF and Horn predicates, a singleton diagonal formula in both fragments, and a selector that fails the stated diagonal stability condition at every input. |

The SAT decider enumerates candidate assignments. The witness theorems concern validation of a supplied certificate. The fragment results concern formula shape. P versus NP remains open.

See [Quickstart](#quickstart) for the build command.

---

## Mathematical Overview (`PNP-01` through `PNP-09`)

### 1. Satisfiability Gadgets, Tseitin Clause Counts, Parity Degree Bounds, and Supporting Lemmas (`PNP-01`, `PNP-02`, `PNP-06`, `PNP-07`, `PNP-08`, `PNP-09` — PROVEN)
- **`PNP-01` (Single-Variable Quartic Boolean-Domain & Unit-Clause Penalty over $\mathbb{R}$)**:
  Defines `cookLevinRealEnergy (x : ℝ) : ℝ := x^4 - 2*x^3 + 2*x^2 - 2*x + 1` (aliased as `cookLevinPenalty`). Proves the Sum-of-Squares decomposition `(x^2 - x)^2 + (x - 1)^2 ≥ 0` over $\mathbb{R}$ and the exact real zero-locus `cookLevinRealEnergy x = 0 ↔ x = 1`.
- **`PNP-02` (Tseitin $3\text{-SAT}$ Single $\mathrm{AND}$-Gate Equi-Satisfiability & Continuous Slack over $\mathbb{R}$)**:
  Proves over `Bool` that `(¬x ∨ ¬y ∨ z) ∧ (x ∨ ¬z) ∧ (y ∨ ¬z) = true ↔ z = (x && y)`, and proves over $\mathbb{R}$ that `tseitinRealSlack x := (x + 2)^2 - (2*x + 3) = (x + 1)^2 ≥ 0` vanishes iff $x = -1$.
- **`PNP-06` (Spectral Discrepancy over $\mathbb{R}$ & Abstract Pointwise Diagonalization over $\alpha$)**:
  Proves `spectralDiscrepancyReal x y = (x - y)^2 ≥ 0` with `= 0 ↔ x = y` over $\mathbb{R}$, and proves that for any indexing type `α` and boolean evaluation table `eval : α → α → Bool`, `diagonalLanguage eval m := !(eval m m)` differs from `eval m m` (`pnp_06_no_machine_decides_diagonalLanguage`).
- **`PNP-07` (Concrete Emitted `List (Clause3 BoolCircuit)` Tseitin 3-CNF Compiler, Verified Clause-List Length Bound $\le 3s + 1$, Strict $\mathrm{NOT}$-Gate Inequality, and Equi-Satisfiability)**:
  Defines the inductive syntax `BoolCircuit` (`var`, `not`, `and`, `or`), recursive evaluation `evalCircuit`, `nodeId`, `canonicalWireEnv`, internal gate count `gateCount`, gate clause count `tseitinGateClauseCount` (counting $2$ clauses per `not` gate and $3$ clauses per `and`/`or` gate), and the concrete 3-CNF compiler `compileTseitinCNF : BoolCircuit → List (Clause3 BoolCircuit)` evaluated via `evalCNF3` and `tseitin3CNFSat`. Proves by structural induction on `c : BoolCircuit` that:
  1. `(compileTseitinGateClauses c).length = tseitinGateClauseCount c` (`pnp_07_emitted_gate_clauses_length`),
  2. The emitted list has exact length `tseitinGateClauseCount c + 1` and upper bound `3 * gateCount c + 1`. The core declaration is `pnp_07_emitted_cnf_length_bound`, and the Mathlib declaration `pnp_07_mathlib_tseitin_equisat_and_size` includes both bounds.
  3. The circuit `.not (.var 0)` emits 3 clauses, while the upper bound is 4 (`pnp_07_single_not_gate_clause_count_strict_lt`).
  4. The core `pnp_07_emitted_cnf_equisat` equates circuit acceptance with the existence of a wire assignment that satisfies both the emitted clauses and `tseitinWireConsistent` for the given input environment. The Mathlib combined theorem pairs the clause-count bounds with the equivalence using wire consistency and a true output wire.
- **`PNP-08` (Hypercube Parity and Coordinate Independence)**:
  1. **Fixed $n = 3$ Certificate**: Proves `cubeFiniteDiff3` (and `realCubeFiniteDiff3`) annihilates every 10-parameter degree-$\le 2$ polynomial (`pnp_08_cubeFiniteDiff3_degAtMost2_eq_zero`, `pnp_08_real_cubeFiniteDiff3_degAtMost2_eq_zero`), whereas `cubeFiniteDiff3 paritySign3 = -8` (`pnp_08_cubeFiniteDiff3_paritySign3_eq_neg_eight`), so no degree-$\le 2$ polynomial computes 3-bit Parity on $\{0,1\}^3$ (`pnp_08_no_deg2_polynomial_computes_parity3`, `pnp_08_mathlib_no_real_deg2_polynomial_computes_parity3`).
  2. **Asymptotic Arbitrary-$n$ (`n : Nat`) Hypercube Theorem**: Defines the $n$-bit Parity sign function `paritySignN` / `paritySignRealN` and the $n$-dimensional hypercube Fourier parity functional `hypercubeFourierParityN` / `realHypercubeFourierParityN` for all $n \in \mathbb{N}$. Proves by induction on $n \in \mathbb{N}$ that:
     - `realHypercubeFourierParityN n (paritySignRealN n) = 2^n > 0` (`pnp_08_all_n_real_parity_fourier_eq_two_pow`, `pnp_08_all_n_parity_fourier_pos`),
     - If changing coordinate $k < n$ leaves a term `f` unchanged, then $\Delta_n(f) = 0$ (`pnp_08_all_n_subdegree_term_annihilated`, `pnp_08_all_n_real_subdegree_term_annihilated`).
     - A finite sum cannot compute $n$-bit parity if each term is independent of at least one of the first $n$ coordinates. The coordinate may differ between terms (`pnp_08_all_n_no_subdegree_polynomial_computes_parity`, `pnp_08_all_n_real_no_subdegree_polynomial_computes_parity`).
- **`PNP-09` (Scalar Distinguishing Inequalities and Boolean Polynomial Example)**:
  The real-valued lemma derives `delta ≤ eps` from `0 ≤ delta`, `delta ≤ prob_C`, `prob_F = 0`, and `|prob_C - prob_F| ≤ eps`. The integer lemma derives `delta_num ≤ eps_num` from `delta_num ≤ C_count`, `F_in_C = 0`, and `C_count - F_in_C ≤ eps_num`. These are scalar implications motivated by the Natural Proofs argument. The companion polynomial example, motivated by algebrization, checks that $x^2 - x$ vanishes on ${0,1}$ and equals $2$ at $x = 2$.

### 2. Formal Counterexamples to Continuous-Relaxation & Monotone-Circuit Shortcut Lemmas (`PNP-03`, `PNP-04`, `PNP-05` — REFUTED BY COUNTEREXAMPLE)
- **`PNP-03`**: Explicit quantifier separation between satisfiable clause-wise projection `clausewiseProjected3Cnf` ($\bigwedge_i \exists z_i$) and unsatisfiable exact existential projection `globalExistentialProjected3Cnf` ($\exists z \bigwedge_i$) on the 8-clause 3-SAT contradiction (`pnp_03_clausewise_vs_global_existential_quantifier_gap`).
- **`PNP-04`**: Complete LP ($\ge 3/2$, attained at $(1/2,1/2,1/2)$) vs IP ($\ge 2$, attained at $(1,1,0)$) optimality and $4/3$ integrality gap on $K_3$ (`pnp_04_k3_lp_integrality_gap_over_reals`).
- **`PNP-05`**: Bilinear cancellation identity $(a_1+a_0)(b_1+b_0) - a_1 b_1 - a_0 b_0 = a_1 b_0 + a_0 b_1$ over `[CommRing R]` (`pnp_05_karatsuba_three_mult_identity`).

---

## Proof Complexity, Lower Bounds & Meta-Barriers (`PNP-10` through `PNP-18`)

All three modules below are `sorry`-free, use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and formalize classical unconditional theorems. They do **not** resolve P versus NP (which remains open).

### Track 1: Proof Complexity ([PvsNPProofComplexity.lean](lean/PvsNPProofComplexity.lean))
- **`PNP-10` (CNF, Resolution, RUP & Extended Resolution Soundness)**: Defines `Literal`, `Clause`, `CNF`, `Assignment`, `resolveOn`, `RUPWitness`, `orExtClauses`, and `xorExtClauses`. Proves `pnp_10a_resolution_sound`, `pnp_10b_or_extension_equisat`, `pnp_10c_xor_extension_equisat`, and `pnp_10d_er_proof_soundness` (any valid Extended Resolution + RUP + Resolution derivation of `[]` proves `¬ Satisfiable F`).
- **`PNP-11` (Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ Unsatisfiability & $\Omega(n)$ Resolution Width Lower Bound)**: Proves `pnp_11a_php_unsat` for all $n \in \mathbb{N}$ and `pnp_11b_php_resolution_width_lower_bound`: for every $n \ge 3$, every Resolution refutation of `phpFormula n` contains a clause of width $\ge n / 3 + 1$.
- **`PNP-12` (Ben-Sasson–Wigderson Tree-Like Resolution Size–Width Tradeoff)**: Proves `pnp_12a_bsw_treelike_size_width`: if every clause in `F` has width $\le w_0$ and `F` admits a tree-like Resolution refutation of size $< 2^d$, then `F` admits a tree-like Resolution refutation of width $\le w_0 + d$.

### Track 2: Circuit, Polynomial & DNF Lower Bounds ([PvsNPCircuitLowerBounds.lean](lean/PvsNPCircuitLowerBounds.lean))
- **`PNP-13` (Shannon's Counting Lower Bound)**: Proves `pnp_13a_shannon_counting_lower_bound`: whenever `(s + 1) * (2 + n + s + s * s) ^ s < 2 ^ (2 ^ n)`, there exists an $n$-bit Boolean function not computed by any valid fan-in-2 circuit of size $\le s$.
- **`PNP-14` (Subdegree Real Polynomial 50%-Error Orthogonality)**: Proves `pnp_14a_subdegree_boolean_disagreement_half`: any $\pm 1$-valued real polynomial of degree $< n$ agrees with $n$-bit Parity on exactly $2^{n-1}$ inputs and disagrees on $2^{n-1}$ inputs ($n \ge 1$).
- **`PNP-15` (Exponential DNF Lower Bound for `PARITY_n`)**: Proves `pnp_15a_parity_dnf_width_ge_n` (every satisfiable implicant has length $\ge n$) and `pnp_15b_parity_dnf_size_ge_two_pow` (every DNF computing `parityBool n` for $n \ge 1$ has $\ge 2^{n-1}$ terms).

### Track 3: Complexity Meta-Barriers ([PvsNPBarriers.lean](lean/PvsNPBarriers.lean))
- **`PNP-16` (Razborov–Rudich Natural Proofs PRF Barrier)**: Proves `pnp_16a_natural_proofs_prf_barrier`: no combinatorial property `P` can simultaneously be `(num/den)`-Large, `UsefulAgainst C`, and fooled within `errNum/errDen < num/den` by a non-empty pseudorandom family `F ⊆ C`.
- **`PNP-17` (Baker–Gill–Solovay Relativization Barrier)**: Models query-bounded oracle machines via causal `OracleTree`s. Proves `pnp_17a_bgs_stratified_collapse` (a universal stratified oracle collapses bounded existential search into a single query) and `pnp_17b_bgs_oracle_separation` (for every countable enumeration of polynomial-depth oracle trees, there exists an oracle `B` whose unary `NP^B` language is not decided by any machine in the enumeration).
- **`PNP-18` (Aaronson–Wigderson Algebrization Obstruction)**: Defines the multilinear extension `mle n f`, proves `mle_eq_on_cube`, and proves `pnp_18a_algebrization_low_degree_obstruction`: any $q$-query machine over a finite alphabet of size $p$ with $p^q < 2^{2^n}$ receives identical transcripts and outputs on at least two distinct $n$-bit Boolean oracles.

---

## Quickstart

### Build the Complexity, Proof Complexity, and Barriers Libraries

Run these commands from the repository root. The toolchain is pinned to Lean 4.15.0.

```bash
lake exe cache get
lake build ComplexitySAT PvsNPProofComplexity PvsNPCircuitLowerBounds PvsNPBarriers
```

Use `import ComplexitySAT` in a Lean file in this project.

### Check the Adjudication Modules

Check the Mathlib module after fetching the cache above.

```bash
lake env lean lean/PvsNPMathlib.lean
```

Check the standalone core module using Lean alone.

```bash
lean lean/PvsNPAdjudication.lean
```

### Compile the LaTeX Manuscript
```bash
pdflatex latex/p_vs_np_adjudication.tex
```

---

## Summary Table

| ID | Formalized Statement / Candidate Shortcut Lemma | Verdict | Mathlib Theorem(s) (`PvsNPMathlib.lean`) | Core Theorem(s) (`PvsNPAdjudication.lean`) |
| :--- | :--- | :--- | :--- | :--- |
| `PNP-01` | **Single-Variable Quartic Penalty**: $E_1(x) = (x^2-x)^2 + (x-1)^2 \ge 0$ ($=0 \iff x=1$) | **PROVEN** | `pnp_01_cookLevinRealEnergy_sos`, `pnp_01_cookLevinRealEnergy_eq_zero_iff`, `pnp_01_cookLevinPenalty_sos_and_zero_locus` | `pnp_01_cook_levin_gadget_nonneg`, `pnp_01_cook_levin_gadget_sos_and_zero_locus` |
| `PNP-02` | **Tseitin $\mathrm{AND}$-Gate Equi-Satisfiability & Slack**: $\mathcal{T}_{\land}(x,y,z) \iff z = x\land y$ and $S(x)=(x+1)^2\ge 0$ | **PROVEN** | `pnp_02_tseitin_and_gadget_equisat`, `pnp_02_tseitinRealSlack_sos`, `pnp_02_tseitinAndGadget_equisat`, `pnp_02_tseitinSlack_sos` | `pnp_02_tseitin_and_gadget_equisat`, `pnp_02_tseitin_and_gadget_equisat_and_slack` |
| `PNP-03` | **Relaxation Shortcut Lemma**: Pairwise $2\text{-SAT}$ surrogate $L_3(1,1) = -4 < 0$ & $\forall i \exists z_i$ vs $\exists z \forall i$ gap | **REFUTED** | `pnp_03_pairwise_2sat_projection_refuted`, `pnp_03_clausewise_vs_global_existential_quantifier_gap`, `pnp_03_pairwise2Sat_projection_refuted` | `pnp_03_pairwise_2sat_projection_refuted` |
| `PNP-04` | **Relaxation Shortcut Lemma**: Odd-cycle $K_3$ LP minimum $\frac{3}{2}$ vs IP minimum $2$ (gap $\frac{4}{3}$) | **REFUTED** | `pnp_04_k3_lp_integrality_gap_refuted`, `pnp_04_k3_lp_integrality_gap_over_reals` | `pnp_04_k3_lp_integrality_gap_refuted` |
| `PNP-05` | **Algebraic Cancellation Identity**: $K(1,1)=-1<0$ & Karatsuba identity over `[CommRing R]` | **REFUTED** | `pnp_05_non_monotone_cancellation_refuted`, `pnp_05_karatsuba_three_mult_identity`, `pnp_05_karatsuba_commRing_identity`, `pnp_05_cancellation_witness_neg` | `pnp_05_non_monotone_cancellation_refuted`, `pnp_05_karatsuba_three_mult_identity` |
| `PNP-06` | **Spectral Discrepancy & Pointwise Diagonalization**: $D_{\mathrm{spec}}(x,y)=(x-y)^2\ge 0$ & $\mathrm{diag}(m)\ne\mathrm{eval}(m,m)$ | **PROVEN** | `pnp_06_spectral_discrepancy_real_sos`, `pnp_06_baker_gill_solovay_diagonal_differs`, `pnp_06_no_machine_decides_diagonalLanguage`, `pnp_06_spectralDiscrepancy_sos`, `pnp_06_bgs_diagonalization_barrier` | `pnp_06_spectral_discrepancy_and_diagonalization_barrier`, `pnp_06_baker_gill_solovay_diagonal_differs` |
| `PNP-07` | **Emitted `List Clause3` Tseitin 3-CNF Compiler**: `(compileTseitinCNF c).length = tseitinGateClauseCount c + 1 ≤ 3s + 1` ($3 < 4$ for single `not`) & Equi-Sat | **PROVEN** | `pnp_07_tseitin_clause_count_linear_bound`, `pnp_07_tseitin_circuit_soundness`, `pnp_07_tseitin_circuit_completeness`, `pnp_07_tseitin_circuit_equisat`, `pnp_07_emitted_gate_clauses_length`, `pnp_07_single_not_gate_clause_count_strict_lt`, `pnp_07_mathlib_tseitin_equisat_and_size` | `pnp_07_tseitin_clause_count_linear_bound`, `pnp_07_tseitin_circuit_soundness`, `pnp_07_tseitin_circuit_completeness`, `pnp_07_tseitin_circuit_equisat`, `pnp_07_emitted_gate_clauses_length`, `pnp_07_emitted_cnf_length_bound`, `pnp_07_single_not_gate_clause_count_strict_lt`, `pnp_07_emitted_cnf_equisat` |
| `PNP-08` | **Parity on the Boolean hypercube**. The 3-bit certificate excludes polynomials of degree at most two. For general $n$, parity differs from any finite sum whose terms each omit at least one of the first $n$ coordinates. | **PROVEN** | `pnp_08_cubeFiniteDiff3_degAtMost2_eq_zero`, `pnp_08_real_cubeFiniteDiff3_degAtMost2_eq_zero`, `pnp_08_cubeFiniteDiff3_paritySign3_eq_neg_eight`, `pnp_08_no_deg2_polynomial_computes_parity3`, `pnp_08_mathlib_no_real_deg2_polynomial_computes_parity3`, `pnp_08_all_n_real_subdegree_term_annihilated`, `pnp_08_all_n_real_parity_fourier_eq_two_pow`, `pnp_08_all_n_real_no_subdegree_polynomial_computes_parity` | `pnp_08_cubeFiniteDiff3_degAtMost2_eq_zero`, `pnp_08_cubeFiniteDiff3_paritySign3_eq_neg_eight`, `pnp_08_no_deg2_polynomial_computes_parity3`, `pnp_08_all_n_subdegree_term_annihilated`, `pnp_08_all_n_parity_fourier_pos`, `pnp_08_all_n_subdegree_sum_eq_zero`, `pnp_08_all_n_no_subdegree_polynomial_computes_parity` |
| `PNP-09` | **Scalar Distinguishing Inequalities and Boolean Polynomial Example** | **PROVEN** | `pnp_09_mathlib_razborov_rudich_natural_proofs_barrier`, `pnp_09_mathlib_algebrization_extension_obstruction` | `pnp_09_razborov_rudich_natural_proofs_barrier`, `pnp_09_algebrization_extension_obstruction` |
| `PNP-10` | **Resolution, RUP & Extended Resolution Soundness** (`PvsNPProofComplexity.lean`) | **PROVEN** | `pnp_10a_resolution_sound`, `pnp_10b_or_extension_equisat`, `pnp_10c_xor_extension_equisat`, `pnp_10d_er_proof_soundness` | — |
| `PNP-11` | **Pigeonhole Principle $\mathrm{PHP}_n^{n+1}$ UNSAT & $\Omega(n)$ Resolution Width Lower Bound** (`PvsNPProofComplexity.lean`) | **PROVEN** | `pnp_11a_php_unsat`, `pnp_11b_php_resolution_width_lower_bound` | — |
| `PNP-12` | **Ben-Sasson–Wigderson Tree-Like Resolution Size–Width Tradeoff** (`PvsNPProofComplexity.lean`) | **PROVEN** | `pnp_12a_bsw_treelike_size_width` | — |
| `PNP-13` | **Shannon's Counting Circuit Lower Bound** (`PvsNPCircuitLowerBounds.lean`) | **PROVEN** | `pnp_13a_shannon_counting_lower_bound` | — |
| `PNP-14` | **Subdegree Real Polynomial 50%-Error Orthogonality vs Parity** (`PvsNPCircuitLowerBounds.lean`) | **PROVEN** | `pnp_14a_subdegree_boolean_disagreement_half` | — |
| `PNP-15` | **Exponential $2^{n-1}$ DNF Size Lower Bound for `PARITY_n`** (`PvsNPCircuitLowerBounds.lean`) | **PROVEN** | `pnp_15a_parity_dnf_width_ge_n`, `pnp_15b_parity_dnf_size_ge_two_pow` | — |
| `PNP-16` | **Razborov–Rudich Natural Proofs PRF Barrier** (`PvsNPBarriers.lean`) | **PROVEN** | `pnp_16a_natural_proofs_prf_barrier` | — |
| `PNP-17` | **Baker–Gill–Solovay Stratified Collapse & Oracle Diagonalization Separation** (`PvsNPBarriers.lean`) | **PROVEN** | `pnp_17a_bgs_stratified_collapse`, `pnp_17b_bgs_oracle_separation` | — |
| `PNP-18` | **Aaronson–Wigderson Multilinear Extension & Finite-Alphabet Algebrization Obstruction** (`PvsNPBarriers.lean`) | **PROVEN** | `mle_eq_on_cube`, `pnp_18a_algebrization_low_degree_obstruction` | — |
