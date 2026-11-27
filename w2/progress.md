# w2 进度（最终状态）

更新时间：2026-11-27 19:50 CST　执行：w2（task-75）　状态：**完成**

## 数据（已完成）
- 复用 w1 的 678 点（**未重算**）+ 新高段 (35978,70000] 唯一 434 点 = **n=1112**（N∈[22054,69878]）。
- 高段：lead 的 4 个 resume-safe 进程扫完 417 点目标 + 断线前我的 27 点，JSONL 共 441 条记录、434 唯一 N；
  7 个重复 N 由两个独立进程各算一次，**c 逐位相同（相对差 0）**；与 u2/h2c 独立记录 5 点重合，相对差 ≤3.3e-15。
- 断点续跑：会话断线导致我最初 2 个 worker 被杀（落盘 27 点）；恢复后未另起 worker（遵循 lead 指示），由 lead 的 4 进程续扫完成。

## 结果（已写入 w2/out/analysis.json, analysis_summary.txt, digest.txt）
- 合并 GPD(q90)：**ξ̂=+0.145，90% 剖面 CI [−0.009,+0.445]，h90=0.300**（目标 ≤0.17 未达）；0 在 CI 内。
- 两套零模型：对数正态 p_bonf=0.0030（显著）；半参数指数尾 H0p p_bonf=**0.1011**（不显著）⇒ **ξ>0 未建立**。
- 剔除 top-1：q90 ξ̂=+0.056（H0p p=0.268）；top-2：−0.113 ⇒ 极值点驱动。
- N-混合控制：low n=678 mean=0.1454 vs high n=434 mean=0.1329（差 −0.0125，置换 p=0.074；KS p=0.073）；合并斜率 −0.0316±0.0103 (p=0.002)。
  分层：low ξ̂=+0.074、high ξ̂=+0.103，meta 合并 +0.087±0.109（Q=0.02，p=0.895 同质）；去趋势 +0.127、块中心化 +0.108。合并 vs 分层差 ~0.05（CI 内，一致性判据通过）。
- 半宽口径：剖面最大单侧 0.300（主口径，未达 0.17）；剖面半宽 0.227；渐近正态（LN null sd）0.163（达 0.17）；H0p null sd 0.181；bootstrap 0.361。
- 所需点数：子样本标度 h90(m)=16.7·m^(−0.575)（R²=0.978）⇒ **n≈2920 才到 0.17**（单点标度 3450）；即还需 ~1800–2400 点。
- 判决：**D3 UNDETERMINED**（子类：CI 含 0 但半宽未达 0.17）——(S) 安全侧未证伪，未支持 "ξ>0 ⇒ (S) 渐近为假"。

## 交付物
- `w2/report.md`（最终报告，311 行）、`w2/prereg.md`（预注册，写于新数据前）、`w2/progress.md`（本文件）。
- `w2/out/analysis.json` / `analysis_summary.txt` / `data_used_w2.json` / `digest.txt` / `ci_scaling.json`。
- 图：`w2/fig_tail_w2.svg`、`fig_verdict_w2.svg`、`fig_nmix_w2.svg`。
- 代码：`w2/analyze_tail2.py`（由 `w2/make_analyze2.py` 从 w1/analyze_tail.py 生成）、`w2/ci_scaling.py`、`w2/figures2.py`（由 `w2/make_figures2.py` 生成）、`w2/gen_targets.py`、`w2/bench2.py`、`w2/digest.py`。
- 原始记录：`w2/out/scan_w2_s0..s3.jsonl`（441 条，434 唯一 N）。
