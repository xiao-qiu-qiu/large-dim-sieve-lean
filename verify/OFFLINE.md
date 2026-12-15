# 大维下界筛的离线复验

解压 `LargeSieve-4.36.0-offline.zip`，在解压目录执行以下命令。需要 Python 3.10+ 标准库和 Lean 4.36.0 Release，Lean 提交为 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。将示例中的 `$bin` 指向包含 `lean` 和 `leanchecker` 的目录。

```powershell
$bin = "<Lean-4.36.0-bin>"
python -B Replay-LargeSieve.py --bin $bin --verify-all
```

脚本逐项核对 `SHA256SUMS`，检查 `large-sieve-export.jsonl` 的版本、摘要、公理、四个定理的证明值索引和类型。随后在空目录清除 `LEAN_PATH` 和 `LEAN_SRC_PATH`，单线程运行 `leanchecker --from-export`。导出文件包含传递证明依赖，内核回放可离线完成。成功时退出码为 0，输出包含 `Lean default kernel accepts the solution`，末行是 `REPLAY PASSED` 和导出文件的 SHA-256。

仅核对摘要和导出结构可用 `python -B Replay-LargeSieve.py --verify-all --inspect-only`。直接调用内核可用以下命令。

```powershell
& "$bin/leanchecker" --from-export large-sieve-export.jsonl
```

## 联合结论与四个分项

`src/Main.lean` 的 `LargeSieve.first_hit_all` 在同一对绝对常数 `C, κ₀` 下证明全部结论。四个分项均直接从该联合定理提取。`src/Statement.lean` 定义单侧上维数 `UpperDim`、无权余项 `R₁`、水平 `level κ C = 2κ + C/κ` 及覆盖结论。`src/Asymptotic.lean` 定义下极限和定量形式。`SieveLimit` 允许有限样本随指标变化，实数比值嵌入 `EReal` 后再取下极限。

- `LargeSieve.first_hit_lower` 给出充分大实维数 κ、每个固定 `B ≥ 0` 的下界筛，归一化下界为 `κ ^ (-(3/2 : ℝ))`。
- `LargeSieve.first_hit_liminf` 在同一水平和下界下给出 `SieveLimit`。
- `LargeSieve.first_hit_quantitative` 给出 `Quantitative`，无权余项的系数为 1。
- `LargeSieve.first_hit_cover` 给出充分大自然数 k 的 `CoverBound k (level k (C+1))`。

`WholeAudit.lean` 列出四条完整命题并核对所属模块。它对 `modules.txt` 中每个模块的全部声明调用 `collectAxioms`，拒绝本地公理，允许的依赖为 `propext`、`Classical.choice`、`Quot.sound`。`audited-types.jsonl` 保存四个已审计的声明类型。`check_export_types.py` 在比较时消除表达式编号、共享方式和绑定变量名的差异。

## 源码复编

准备一个已构建依赖包的 Lake 项目。`lean-toolchain` 和 `lake-manifest.json` 给出版本，其中 Mathlib 锁定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。`SOURCE_LOCK.json` 记录包版本、源码 SHA-256、模块依赖、编译次序和审计入口摘要。

```powershell
python -B rebuild.py --project "<pinned-Lake-project>" --bin $bin --out "../large-sieve-rebuild"
```

`--out` 选择一个尚未创建的目录，省略时自动新建临时目录。复编先核对清单和源码锁，再从 `src/Audit.lean` 的导入闭包确定编译顺序。Lean 搜索路径只含新输出目录、锁定依赖包的构建目录及工具链自带库。上游 Mertens 从包内源码编译。本题源码和 `WholeAudit.lean` 使用 `-j1`、关闭自动隐式参数并将警告视为错误。脚本核对实际审计模块与源码闭包，比较复编和包内的四个类型摘要，成功时输出 `REBUILD PASSED`。

`passed.log` 列出编译顺序，`Audit.log` 和 `WholeAudit.log` 记录审计输出，`replay.log` 记录导出文件的首次回放。归档外的同名 `.zip.sha256` 可用于核对 ZIP 本身。

## 上游来源

`src/CovMertens.lean` 导入 `Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens`。包内按模块路径保留该文件及原始来源注释，SHA-256 为 `66e6c049eb49ffe5575475818e2eb8e38365c7be3febef1573a12299d7b22bed`。

该文件注明加权素数和来自 Goldbach `5a7853e`，改编自 PrimeNumberTheoremAnd 的 `IEANTN/Mertens.lean`，版本 `c39a751132c88b6e8080b74c74023fd95b3d8be0`。素数倒数和与素数乘积论证摘自 Sushaan Kandukoori 的 erdos-straus-lean，版本 `f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660`。Apache-2.0 许可全文见 `LICENSE-Apache-2.0.txt`。
