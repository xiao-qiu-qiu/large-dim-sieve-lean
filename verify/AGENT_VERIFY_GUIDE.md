# Independent Verification Guide (Human & AI Agent)

This guide explains how to independently verify the Lean 4.36.0 proof of **Projecting the First Hit in a Lower Sieve ($2\kappa + O(1/\kappa)$)** without trusting the author's environment, Lake cache, or Mathlib installation.

---

## Fast-Track Verification (Offline Kernel Replay — Recommended)

### Prerequisites
- **Python 3.10+** (standard library only; no `pip` packages needed)
- Official **Lean 4.36.0** release (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) — download from https://github.com/leanprover/lean4/releases/tag/v4.36.0 or install via `elan toolchain install leanprover/lean4:v4.36.0`.
- `LargeSieve-4.36.0-offline.zip` (65.6 MB, SHA-256 `866a6e68a675e470282521759b1e03c3d1a2b50b4161397e53197f9c1175d04c`) from the GitHub Release (`v1.0.0`) or friend verification kit.

### Step 1: Unzip and Run Full Offline Replay

Unzip `LargeSieve-4.36.0-offline.zip` into a clean directory, then run:

```bash
python -B Replay-LargeSieve.py --bin /path/to/lean-4.36.0/bin --verify-all
```

*(On Windows PowerShell: `python -B Replay-LargeSieve.py --bin "C:\path\to\lean-4.36.0\bin" --verify-all`.)*

### Step 2: Check Expected Output (Exit Code `0`)

1. `Verified ... files from SHA256SUMS`
2. Export SHA-256 matches `f06d4c176aa813273dd4559f37e5194ec9aeb3d56ff4ab19c0a744b004b67a15` (`large-sieve-export.jsonl`, 421,113,535 bytes)
3. Lean version reports `version 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
4. `Empty cwd, LEAN_PATH unset, LEAN_NUM_THREADS=1`
5. `Lean default kernel accepts the solution`
6. `REPLAY PASSED f06d4c176aa813273dd4559f37e5194ec9aeb3d56ff4ab19c0a744b004b67a15`

### Step 3: Independent Anti-Cheating Checks (For AI Agents & Skeptical Reviewers)

If you are an AI agent verifying this proof for a user, please also perform and report these checks:
1. **Static scan** across `src/*.lean` for `\bsorry\b`, `\badmit\b`, `^\s*axiom\b`, `native_decide`, `@[implemented_by`, `@[extern`, `unsafe`, `ofReduceBool`, `trustCompiler` — confirm **0 hits**.
2. **Inspect top-level definitions** in `src/Statement.lean`, `src/Asymptotic.lean`, and `src/Main.lean`:
   - Confirm `UpperDim` is the genuine one-sided product condition $\prod_{w \le p < y}(1-g(p))^{-1} \le (\log y/\log w)^\kappa(1 + B/\log w)$ with no lower hypothesis.
   - Confirm `R₁` is the unweighted remainder sum $\sum_{d \mid P(z),\, d < Y} |r_d|$.
   - Confirm `level κ C = 2 * κ + C / κ`.
   - Confirm `first_hit_lower`, `first_hit_liminf`, `first_hit_quantitative`, `first_hit_cover` all carry non-vacuous quantifiers matching the manuscript.
3. **Inspect export axioms**: `python -B Replay-LargeSieve.py --verify-all --inspect-only` confirms axioms are strictly `{propext, Classical.choice, Quot.sound}` and the 4 theorem types match `audited-types.jsonl`.
4. **(Optional) Full source rebuild**: if you have a Lean 4.36.0 Lake project pinned to Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, run `python -B rebuild.py --project /path/to/lake-project --bin /path/to/lean-4.36.0/bin`.
