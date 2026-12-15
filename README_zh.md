# 在首次命中处作投影的大维下界筛：$2\kappa + O(1/\kappa)$（Lean 4.36.0）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#验证摘要)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (8 页)](paper/large_dim_sieve_paper.pdf) · [中文译本 PDF (5 页)](paper/large_dim_sieve_paper_zh.pdf) · [独立复验指南](verify/AGENT_VERIFY_GUIDE.md)

本仓库包含一套无条件的 **Lean 4.36.0** 形式化证明与自包含中英文论文：在标准**单侧**上维数条件和**无权**余项估计 $R_1$ 下，对任意充分大的固定实维数 $\kappa$，证明筛选水平 $2\kappa + C/\kappa$ 足以给出正的下界筛，从而将 Selberg 经典大维基准 $2\kappa + 0.4454$ 中的固定正加法盈余推进至 $O(1/\kappa) \to 0$。

---

## 核心定理

在有限非负加权空间上对素数 $p < z$ 给定事件 $E_p$，局部密度 $0 \le g(p) < 1$，$V = \prod_{p<z}(1-g(p))$，无权余项 $R_1(Y) = \sum_{d \mid P(z),\, d < Y}|r_d|$。假设单侧上维数条件成立：

$$
\prod_{w \le p < y}(1 - g(p))^{-1} \le \left(\frac{\log y}{\log w}\right)^\kappa \left(1 + \frac{B}{\log w}\right) \qquad (2 \le w \le y \le z).
$$

- **定理 1（下界筛与定量界）**：存在绝对常数 $C,\kappa_0 > 0$，使得对任意固定实数 $\kappa \ge \kappa_0$，只要 $R_1(z^{2\kappa+C/\kappa}) = o(XV)$，就有 $\liminf_{z\to\infty} \frac{S}{XV} \ge \kappa^{-3/2}$；并且对充分大 $z$ 有定量下界 $S \ge c_{\kappa,B} XV - R_1(z^{2\kappa+C/\kappa})$。
- **推论 1（多禁类整数覆盖）**：对任意充分大的固定整数 $k$，若一段连续整数被至多 $N$ 个素数覆盖、且每个素数 $p$ 至多禁用 $\min(k,p-1)$ 个剩余类，则该区间长度至多为 $O_k(N^{2k+(C+1)/k})$。

### 与既有文献对照

| 方法 / 文献 | 大维数充分筛选水平 | 余项权重 | 超出 $2\kappa$ 的加法盈余 | 形式化 |
|---|---|---|---|---|
| $\Lambda^2\Lambda^-$（Franze, 2011） | $2\kappa + 19/36 \approx 2\kappa + 0.5278$ | 加权 | $+0.5278$ | 纸笔 |
| Selberg（1991, §14 (14.40)） | $2\kappa + 0.4454$ | 加权 | $+0.4454$ | 纸笔 |
| **本仓库（首次命中投影法）** | **$2\kappa + C/\kappa$** | **无权（$R_1$）** | **$O(1/\kappa) \to 0$** | **Lean 4.36.0** |

---

## 离线一键内核复验（无需 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载 `LargeSieve-4.36.0-offline.zip`（65.6 MB），解压到空目录，使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -B Replay-LargeSieve.py --bin /path/to/lean-4.36.0/bin --verify-all
```

成功标志：退出码 `0`，输出 `Lean default kernel accepts the solution` 与 `REPLAY PASSED f06d4c176aa813273dd4559f37e5194ec9aeb3d56ff4ab19c0a744b004b67a15`。详细步骤（含 AI Agent 一键自动核验指令）见 [`verify/AGENT_VERIFY_GUIDE.md`](verify/AGENT_VERIFY_GUIDE.md)。

---

## 验证摘要

- **源码规模**：76 个本地模块 + 1 个初等 Mertens 模块（共 77 模块、919 条声明、763 条定理），零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、不使用 Siegel 定理。
- **公理集合**：严格为 `{propext, Classical.choice, Quot.sound}`。
- **诚实边界**：本成果将大维筛选水平的加法盈余压至 $O(1/\kappa)\to 0$，但斜率仍为 $2$，不宣称负次阶项，也不给出显式数值起始维数 $\kappa_0$ 或随 $z$ 增长的 $\kappa$ 一致性。

---

## AI 贡献声明与致谢

> 本研究通过人机协作完成。核心数学证明与 Lean 4 形式化**主要由 AI 系统（GPT-6.3-Astra，经由 Dots 与 Codex）完成**。**Gemini 4 Neon**（Antigravity）协助完成了顶层声明与公理审计、复验包封装、中英文论文修订与仓库整理。人类作者负责选题、工作流编排、独立复验与学术诚信审核，并对公开发布的成果承担责任。

感谢 **Lean 4.36.0**、**Mathlib**（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），以及 [Goldbach 证明仓](https://github.com/CGandGameEngineLearner/goldbach-proofs)（`db8f5430ed530c5e27ef5c3cd4e66cd443203cff`，源自 `PrimeNumberTheoremAnd`）提供的单条初等 Mertens 引理。
