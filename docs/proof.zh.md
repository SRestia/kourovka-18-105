# Wilson 18.105 的有限代入证明

设 $k=\mathbf F_p$，$S_d=k[[y_1,\ldots,y_d]]$，$R$ 为 Wilson 的全系数可数变量环，$I$ 为零常数项理想。讲义将原变量编号为 $x_1,x_2,\ldots$，Lean 的编号从 $0$ 开始，故 $x_i$ 对应 `MvPowerSeries.X (i-1)`，锚点 $a=x_1$ 对应 `MvPowerSeries.X 0`。对每个 $f\in I$，我们将选出一个一次形式 $L_f$，使抽象理想

$$
U=(f-L_f^p:f\in I)
$$

避开 $a$。这就给出题目要求的真理想，因为 $L_f\in I$，且 $f\equiv L_f^p\pmod U$，故 $U+I^2=I$。

### 哪些有限组关系可用

记 $\pi_N:R\to S_N$ 为保留前 $N$ 个原变量的投影。设 $F\subset I$ 有限。如果存在正整数 $N,d$、一个 $k$-代数同态 $v:S_N\to S_d$，及 $r=d-1-|F|\ge0$ 个辅助元，使 $v\pi_N(a)$、各 $v\pi_N(g)$（$g\in F$）和这 $r$ 个辅助元生成的理想的根是 $S_d$ 的极大理想，就称 $F$ 可用。源与目标的变量数各自选取。$v$ 与目标常数项的复合满射到 $k$，而源是局部环，所以 $v$ 保持零常数项。空集可用，取 $N=d=1$ 及恒等映射。

若 $F$ 可用，则 $a\notin(F)_R$。否则在其见证中可删去 $v\pi_N(a)$，留下至多 $d-1$ 个生成元，而理想的根仍为极大理想。这与 Krull 高度定理及 $\dim S_d\ge d$ 矛盾。后一维数界也可沿逐次置零一个变量得到。对应的 Lean 定理是 `anchor_survives_parameters`。

### 延伸有限见证

对系数列 $b\in k^{\mathbb N}$ 写 $L_b=\sum b_ix_i$。固定可用的 $F$、其见证和 $f\in I$。除有限多个 $b$ 外，$F\cup\{f-L_b^p\}$ 仍可用。

为证此事，引入一个参数 $t$，令 $T=S_d[[t]]$。先保留前 $N$ 个变量，并令 $x_{N+j}\mapsto t^j$（$j\ge1$），得到 $R\to S_N[[t]]$。在 Lean 编号中，第一个尾变量的下标是 $N$，它的像为 $t$。求固定的 $t^j$ 系数时，尾部只有有限多种单项式有贡献。收集后得到的系数 $c_j$ 是 $S_N$ 中的一个完整幂级数。再用 $\sum_j c_jt^j\mapsto\sum_j v(c_j)t^j$ 定义 $D:R\to T$。这是同态，因为乘积的每个 $t$ 系数都是有限个系数乘积之和。这里只对整个 $c_j$ 应用已有的代数同态 $v$，无需假设 $v$ 连续。置 $t=0$ 后所得映射为 $v\pi_N$。$D(L_b)$ 是只由前 $N$ 个系数决定的首段值，加上尾级数 $\sum_{j\ge1}b_{N+j}t^j$。

令 $J\subset T$ 由 $D(a),D(F)$ 和旧辅助元生成。由旧见证和 $T/(t)=S_d$，有 $\sqrt{J+(t)}=\mathfrak m_T$。在 Noether 局部环 $B=T/J$ 中，记 $t$ 的像仍为 $t$，则 $\sqrt{(t)}=\mathfrak m_B$。因此 $\mathfrak m_B$ 是唯一包含 $(t)$ 的素理想，特别是 $(t)$ 上的极小素理想。对这个素理想应用 Krull 主理想定理，得 $\operatorname{ht}(\mathfrak m_B)\le1$，故 $\dim B\le1$。避开 $t$ 的素理想都严格包含于 $\mathfrak m_B$，因而是极小素理想，只有有限多个。对其任一个 $P$，自然映射 $k[[t]]\to B/P$ 单射，因为源中每个非零级数都是 $t$ 的幂乘一个单位。

固定 $P$ 和 $b$ 的首段。若两条尾部都满足 $D(f-L_b^p)\in P$（这里取在 $B$ 中的像），则它们在整环 $B/P$ 中有相同的 $p$ 次方。Frobenius 单射，首段相同，故两条尾级数在 $B/P$ 中相等。上述单射表明每个系数都相等。首段至多有 $p^N$ 种，于是全部例外有限。对其余 $b$，在 $B$ 中每个含 $D(f-L_b^p)$ 的素理想都含 $t$，故加入这个新关系后，所得理想 $L\subset T$ 以 $\mathfrak m_T$ 为根。新关系零常数，保证 $L\subset\mathfrak m_T$。

还需恢复只保留有限多个原变量的见证。取 $e$ 使 $\mathfrak m_T^e\subseteq L$，固定 $M\ge e$。把 $D$ 中所有 $x_{N+j}$（$j>M$）改送零。对每个原级数，变化量都可被 $t^{M+1}$ 整除，因此属于 $\mathfrak m_T L$。生成 $L$ 的每一项在商 $L/\mathfrak m_T L$ 中保持原像；由 Nakayama 引理，改动后的有限列表仍生成 $L$。新代入经 $S_{N+M}$ 分解，目标 $T\cong S_{d+1}$，辅助元个数仍为 $r$。若新关系已在 $F$ 中，沿用旧见证；否则目标维数与关系数都恰增一。这就证明了有限例外断言。

### 从有限组得到一个抽象理想

令 $\kappa=2^{\aleph_0}$。单项式总数可数，每条系数列又确定一个不同的一次形式，因此 $|I|=|k^{\mathbb N}|=\kappa$。以该基数的初始序数把 $I$ 枚举为 $(f_\alpha)_{\alpha<\kappa}$。在第 $\alpha$ 步，要求新关系 $g_\alpha=f_\alpha-L_{b_\alpha}^p$ 能接到每个先前的有限关系集之后。先前有限子集的数目至多为 $\lambda=\max(\aleph_0,|\alpha|)<\kappa$。每个集合只排除有限多个系数列，故被排除的并集基数至多为 $\lambda$，仍有系数列可选。递归实际只需要每组有限旧关系的例外集至多可数，因为 $\lambda\cdot\aleph_0=\lambda$。上一节证明的有限性给出了更强的界。这一步在通常的选择公理下有效，对连续统的共尾数没有额外假设。

为验证递归始终保持可用性，把任意非空有限组写为 $g_{\alpha_1},\ldots,g_{\alpha_m}$，其中 $\alpha_1<\cdots<\alpha_m$。这组下标有最大元 $\alpha_m$。在选择 $g_{\alpha_m}$ 时，前 $m-1$ 个关系已构成可用的有限组，因此新组也可用。归纳起点是空集。这个理由也适用于下标的极限阶段。于是所有有限组都生成不含 $a$ 的理想。抽象理想的每个元素只使用有限个生成元，所以 $a\notin U$。

有限切片路线来自独立盲推，单参数有限例外来自随后的复核。取源、目标变量数可分别选择的同态，让截断后的见证直接进入下一步。证明使用的是交换代数的 Krull 高度定理、Noether 环极小素理想的有限性和 Nakayama 引理。[Lean 最终定理](../proof/WilsonFinal.lean) · [源码哈希及公理审计](../verification/lean-verification-stdout.txt)
