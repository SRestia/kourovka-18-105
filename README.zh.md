# Kourovka 18.105 · Wilson 的无穷变量形式幂级数理想问题：肯定解答

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24828360.svg)](https://doi.org/10.5281/zenodo.24828360)

对任意素数 $p$，令 $R$ 为 $\mathbf F_p$ 上可数多个交换变量的全系数形式幂级数环，每个有限支撑单项式的系数都可任取。令 $I$ 是零常数项的极大理想。John S. Wilson 所问的抽象理想 $U$ 存在，并且满足

$$
U\subsetneq I,\qquad U+I^2=I.
$$

构造为每个 $f\in I$ 选取一个一次形式 $L_f$，再令 $U$ 由全部 $f-L_f^p$ 生成。这样 $f$ 模 $U$ 都是 $p$ 次方。证明的关键是选取这些关系时，使每个有限子集生成的理想都避开 $x_1$。于是 $x_1\in I\setminus U$，同时 $U+I^p=I$。[Wilson 原题，第 138 页](https://arxiv.org/pdf/1401.0300v51#page=138) · [中文完整推导](docs/proof.zh.md)

有限代入证明已经形式化。另一份证明采用 Erman、Sam、Snowden 的分次多项式环定理，通过逐次开 $p$ 次根分离任意有限组关系。[英文论文 PDF](paper/wilson-18-105.pdf) · [TeX 源文件](paper/wilson-18-105.tex) · 预印本：[doi:10.5281/zenodo.24828360](https://doi.org/10.5281/zenodo.24828360) · [分次坐标证明](docs/graded-proof.md)

## 从克隆的仓库复算

安装 Git、elan 和 Python 3 后，在仓库根目录运行

```sh
lake exe cache get
lake build
lake env python tools/verify.py
```

若系统的 Python 3 命令为 `python3`，在最后一行替换即可。仓库固定 Lean 4.33.1 和 mathlib 提交。验证器在空目录中重编全部十个模块，分别按 $I^2$ 和“所有两元素乘积生成的理想”核对原题。最终定理 `Kourovka18105.wilson_solution` 与两次原题核对均只依赖 `propext`、`Classical.choice`、`Quot.sound`。[最终定理](proof/WilsonFinal.lean) · [十个源码哈希及公理输出](verification/lean-verification-stdout.txt) · [单文件证明与复算方法](standalone/README.md)

本仓库由 SRestia 发布，数学推导和 Lean 代码由 Codex 协助完成。Claude Code 另在空目录中重编并独立核对了题面。2026 年 12 月 4 日的发布前复查在所查来源中未发现 18.105 的在先公开解答或形式化。[归属与复核](verification/provenance-and-review.md) · [查新范围与限制](verification/literature-check.md) · [English](README.md)

首次公开提交已包含两份数学证明与完整 Lean 源码。从 GitHub 全新克隆后，在 Linux 上通过了模块构建、原题双重陈述核对、单文件逐字节重建和单文件直接编译。[首发提交](https://github.com/SRestia/kourovka-18-105/commit/44e4597d163889091f501b4cec37ff397624eff0) · [复算原始输出](verification/public-clone-linux.txt) Windows 也从 GitHub 重新克隆，通过模块构建、原题核验和单文件逐字节重建。[Windows 复算输出](verification/public-clone-windows.txt)

## 本项目中的难度评级

在我们的项目中，这道题评为 **55/120，第 3-high 层**。

**评分方法。** 分数评的是题目本身的难度，按题目被解决之前的状态估计，不因后来出现的新工具（包括我们自己的方法）或我们解题的快慢而降低；属主观估计，误差约 ±10。由一个 AI 模型提出分数，另一家厂商的模型质疑并调整。尺子从 1 到 120，分六层，每层 20 分，再按三分位分为 low、medium、high；千禧年难题级在 120。大致每升一层，所需投入增加一个数量级。已解决的名题按其解决之前的难度放置。校准点：Elizalde 猜想 6.2 ≈ 52，Chen–Lin 问题 6.2 ≈ 58。

| 层 | 分数 | 大致投入 | 参照 |
| --- | --- | --- | --- |
| 1 | 1–20 | 课程习题 | — |
| 2 | 21–40 | 竞赛高手几小时到几天 | 奥数难题 |
| 3（low / medium / high） | 41–47 / 48–53 / 54–60 | 强博士生或专家几周到几个月 | 论文末尾的问题；问题栏与 Kourovka 类问题 |
| 4（low / medium / high） | 61–67 / 68–73 / 74–80 | 专家几个月到几年，或大规模计算 | R(4,5) = 25；不存在 10 阶射影平面 |
| 5（low / medium / high） | 81–87 / 88–93 / 94–100 | 开放几十年，顶尖团队突破 | 敏感度猜想；四色定理；素数间隔有界 |
| 6（low / medium / high） | 101–107 / 108–113 / 114–120 | 半个世纪到上百年的中心问题，直至千禧年难题 | Mordell 猜想；费马大定理；庞加莱猜想 |
