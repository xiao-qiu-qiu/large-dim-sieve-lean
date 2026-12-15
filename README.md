# Projecting the First Hit in a Lower Sieve: $2\kappa + O(1/\kappa)$ in Large Dimension (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (8 pages)](paper/large_dim_sieve_paper.pdf) · [中文译本 PDF (5 pages)](paper/large_dim_sieve_paper_zh.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional **Lean 4.36.0** formalization and self-contained manuscript proving that under a **one-sided** upper dimension condition and an **unweighted** remainder estimate $R_1$, a positive lower sieve holds at level $2\kappa + C/\kappa$ for every sufficiently large fixed real dimension $\kappa$, driving the additive excess above $2\kappa$ to zero as $\kappa \to \infty$.

---

## Main Result

Consider a finite nonnegatively weighted space with events $E_p$ for primes $p < z$, local densities $0 \le g(p) < 1$, $V = \prod_{p < z}(1 - g(p))$, and unweighted remainder $R_1(Y) = \sum_{d \mid P(z),\, d < Y} |r_d|$. Assume the **one-sided** upper dimension hypothesis:

$$
\prod_{w \le p < y} (1 - g(p))^{-1} \le \left(\frac{\log y}{\log w}\right)^\kappa \left(1 + \frac{B}{\log w}\right) \qquad (2 \le w \le y \le z).
$$

**Theorem 1.** There exist absolute constants $C, \kappa_0 > 0$ such that for every fixed real $\kappa \ge \kappa_0$, if the one-sided condition holds and $R_1(z^{2\kappa + C/\kappa}) = o(XV)$ as $z \to \infty$, then

$$
\liminf_{z \to \infty} \frac{S}{XV} \ge \kappa^{-3/2},
$$

and quantitatively $S \ge c_{\kappa,B} XV - R_1(z^{2\kappa + C/\kappa})$ for all sufficiently large $z$.

**Corollary 1 (Multi-class covering).** For every sufficiently large fixed integer $k$, any block of consecutive integers covered by at most $N$ primes, forbidding at most $\min(k, p-1)$ residue classes modulo each prime $p$, has length $O_k(N^{2k + (C+1)/k})$.

### Comparison with Prior Literature

| Method / Reference | Sufficient Lower-Sieve Level (large $\kappa$) | Remainder Weight | Additive Excess over $2\kappa$ | Formalization |
|---|---|---|---|---|
| $\Lambda^2\Lambda^-$ (Franze, 2011) | $2\kappa + 19/36 \approx 2\kappa + 0.5278$ | Weighted | $+0.5278$ | Paper |
| Selberg (1991, §14 (14.40)) | $2\kappa + 0.4454$ | Weighted | $+0.4454$ | Paper |
| **This repository (First-hit projection)** | **$2\kappa + C/\kappa$** | **Unweighted ($R_1$)** | **$O(1/\kappa) \to 0$** | **Lean 4.36.0** |

---

## Formal Statements

All five exported declarations live in [`lean/src/Main.lean`](lean/src/Main.lean) under namespace `LargeSieve` (with `UpperDim`, `R₁`, `level κ C = 2*κ + C/κ`, and `CoverBound` defined in [`lean/src/Statement.lean`](lean/src/Statement.lean)):

```lean
theorem first_hit_all :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      (∀ κ : ℝ, κ₀ ≤ κ → ∀ B : ℝ, 0 ≤ B →
        Lower R₁ κ B (level κ C) (κ ^ (-(3/2 : ℝ))) ∧
        SieveLimit κ B (level κ C) (κ ^ (-(3/2 : ℝ))) ∧ Quantitative κ B (level κ C)) ∧
      (∀ k : ℕ, κ₀ ≤ (k : ℝ) → CoverBound k (level k (C+1)))
```

Four individual corollaries are extracted directly from `first_hit_all`: `LargeSieve.first_hit_lower`, `LargeSieve.first_hit_liminf`, `LargeSieve.first_hit_quantitative`, and `LargeSieve.first_hit_cover`.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download `LargeSieve-4.36.0-offline.zip` (65.6 MB) from the **GitHub Release (`v1.0.0`)** assets, unzip it to an empty directory, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -B Replay-LargeSieve.py --bin /path/to/lean-4.36.0/bin --verify-all
```

Expected verified output (exit code `0`):
- Manifest SHA-256 verification of all bundled files
- Export SHA-256 `f06d4c176aa813273dd4559f37e5194ec9aeb3d56ff4ab19c0a744b004b67a15` (`large-sieve-export.jsonl`, 421,113,535 bytes)
- Axioms strictly `{propext, Classical.choice, Quot.sound}`
- `Lean default kernel accepts the solution`
- `REPLAY PASSED f06d4c176aa813273dd4559f37e5194ec9aeb3d56ff4ab19c0a744b004b67a15`

See [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md) for complete standalone & AI-agent verification instructions.

---

## Verification Summary

- **Proof corpus**: 76 local Lean modules + 1 elementary Mertens module (77 modules total, 919 declarations, 763 theorems); zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero Siegel theorem.
- **Axiom footprint**: strictly `{propext, Classical.choice, Quot.sound}` across every declaration in every module (`WholeAudit.lean`).
- **Empty-environment kernel replay**: Passed `leanchecker --from-export` twice cleanly with `LEAN_PATH` unset and `LEAN_NUM_THREADS=1`.

---

## Scope and Honest Boundaries

1. **Slope remains $2$**: This theorem drives the additive excess above $2\kappa$ down to $O(1/\kappa) \to 0$, but does not reduce the leading slope below $2$ or prove Brady's conjectured negative secondary term.
2. **Fixed dimension, non-explicit $\kappa_0$**: Neither joint uniformity for $\kappa$ growing with $z$ nor an explicit numerical starting dimension $\kappa_0$ is claimed.
3. **Peer review**: Lean kernel replay verifies formal logical validity from the three standard axioms; external mathematical peer review remains open and welcome.

---

## AI Contribution Statement & Acknowledgements

> This work was conducted through human–AI collaboration. The core mathematical proof and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex). **Gemini 4 Neon** (via Antigravity) assisted with independent top-level statement/axiom auditing, verification-kit packaging, manuscript editing, the Chinese edition, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.

**Upstream Acknowledgements:**
- **Lean 4.36.0** and **Mathlib** (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- Single elementary Mertens lemma (`Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens`) from the locked [Goldbach proof repository](https://github.com/CGandGameEngineLearner/goldbach-proofs) (commit `db8f5430ed530c5e27ef5c3cd4e66cd443203cff`), adapted from `PrimeNumberTheoremAnd`.
