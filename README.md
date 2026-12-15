# 双陈问题研究记录

2026 年 12 月 15 日至 16 日（香港时间） · 私有研究归档 · `L-goldbach-fixed-target-single-prime-double-chen`

**双陈原题尚未解决。** 本次最强的 Lean 结果是在狄利克雷 L 函数的广义黎曼猜想（GRH）前提下，将两侧同时限制到各至多四个素因子，并给出数量下界。原题要求各至多两个。本文保留了可复用的证明、归约和计算证书，没有向研究台提交解答。

## 已证明的结果

[冻结命题](verification/frozen-statement.txt)要求对所有充分大的 $N\equiv 0,4\pmod{6}$，在 $[\lfloor N/3\rfloor,\lfloor 2N/3\rfloor]$ 中找到至少 $cN/(\log N)^3$ 个素数 $p$，其中 $c>0$ 与 $N$ 无关。对 $p+2$ 和 $N-p$ 中的每一个，都要求它本身是素数，或是两个不同素数 $q<r$ 的乘积且 $q^{12}>N$。

用 $C_k(N)$ 表示该区间中满足以下条件的素数 $p$ 的集合。两侧的数均大于 1、无平方因子、彼此互素，每个素因子都大于 $N^{1/12}$，且每侧至多有 $k$ 个素因子。

| Lean 结果 | 结论 |
| --- | --- |
| [four_uniform](lean/FourResult.lean) | 在 `ProgressionGRH` 前提下，$\#C_4(N)\ge cN/(\log N)^3$ 对所有充分大的上述 $N$ 成立。 |
| [four_proportion](lean/FourDensity.lean) | 在同一前提下，粗筛候选中落在 $C_4(N)$ 内的比例至少为 $3/200$，另有一个正的 $N/(\log N)^3$ 量级余项。 |
| [frozen_iff_two 和 frozen_iff_four_gap](lean/CleanEquiv.lean) | 原题等价于给 $\#C_2(N)$ 建立同阶下界，亦等价于给下面的计数差建立同阶下界。 |
| [frozen_of_exceptional_bound](lean/FourToTwo.lean) | 在 `ProgressionGRH` 前提下，若进一步证明下述异常集合的统一比例上界，即可推出原题。 |

这里 **1.5% 的分母** 是 `bandSet N` 的大小。它只计入左开右闭区间 $(\lfloor N/3\rfloor,\lfloor 2N/3\rfloor]$ 中满足 $p\equiv5\pmod6$ 的素数，且不存在素数 $q\ge5$ 满足 $q^{12}\le N$ 并整除 $(p+2)(N-p)$。这一比例不能外推到全部素数或双侧二因子解。

## 离原题还差什么

在 $C_4(N)$ 内，令 $E_L$ 和 $E_R$ 分别表示左侧和右侧有三个或四个素因子的点。Lean 已证明精确计数式

$$
\#C_2(N)=\#C_4(N)-\#(E_L\cup E_R).
$$

按并集扣除能避免把两侧同时超标的点扣两次。一条足够的后续路线是找到固定的 $\rho<1$，使所有充分大的可容许 $N$ 都满足 $\#(E_L\cup E_R)\le\rho\#C_4(N)$。**这个估计仍未证明。** 现有有限样本无法保证如此一致的渐近界。

## 值得复用的方法

1. [二维 β 筛与有理数证书](methods/sieve/README.md)把筛权常数写成可以逐步核查的有理界，生成器能逐项核对六个 Lean 模块。
2. [有序素因子分箱与动态规划](methods/boxes/boxes.md)把每侧至少五个素因子的损失拆成有限层。按证明中的归一化，单侧主项损失至多 $1.284384\times1.03\times0.269<0.356$，两侧扣除后仍有 $0.723-2\times0.356=0.011$ 的余量。这是加权估计的中间常数。
3. [有限矩模型](methods/moments/README.md)给出精确有理数证书，说明在所测试的置换模型中，一些边际与奇偶信息仍允许目标事件概率为零。结论仅适用于相应模型，不能据此否定原题。
4. [另一条条件归约](methods/sieve/transfer.md)列出了进一步需要的算术级数分布估计。[非对称分箱方案](methods/boxes/p35.md)含有限计算。这两份探索均没有完成原题的 Lean 证明。

[分层计数](counts/layer_counts.csv)含 6 个完整目标区间及 16 个局部窗口，后者用于检查 $5,7,11,13$ 的十二次幂附近筛界跳变。[早期计数](counts/band_counts.csv)另含 18 组试验。对应脚本需要 NumPy，重新运行时会改写同名 CSV。

## 复核

使用 Python 3.10 或更新版本。第二条命令还需要 Node.js，运行时请保留 Python 断言。

```sh
python -B verify.py
python -B verify.py --certificates
```

第一条检查 [69 份 Lean 源码的 SHA-256](verification/lean-sources.json)。第二条另跑 8 项有限计算，参见[实际输出](verification/checks.txt)。两条命令均不调用 Lean。

[Lean 审计入口](lean/StudyAudit.lean)及[当次编译输出](verification/StudyAudit.txt)记录了七个声明的公理依赖，均仅列出 `propext`、`Classical.choice`、`Quot.sound`。GRH 是相关定理的显式参数，归档没有证明 GRH。原工作区中已编译相关模块，归档后复核了源码哈希与有限证书，未从空缓存重编整个项目。

若要按依赖顺序重新编译，先准备 [goldbach-proofs 基线](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/69e74d46c35d20077bc39b480cef91352bcdd5b7) 的 `lean` 工程与已编译的 mathlib，确保 `lake`、`lean` 可用。工具链为 Lean 4.36.0，mathlib 版本为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将下方路径换成该工程的实际目录。脚本在临时目录写入编译产物。

```sh
python -B verify.py --lean-project /path/to/goldbach-proofs/lean
```

## 来源与许可

- 筛法基础取自 [wenan4 的 DoubleChen 研究笔记](https://gist.github.com/wenan4/f180ef8cece99b59eddb858e07cefe4d)及[相关讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/8863)，并参考上游 `Conjectures/Cuts/Task53315ea94d81272b7a2b7e5e.lean`。保留原有署名。`DoubleChenPrimeRows`、`DoubleChenBetaCore` 和 `DoubleChenBetaWeights` 有本地修改，`FineBeta` 系列与 `BoundUpper` 含改编内容。
- `GrhProgressionError` 和 `CentralSieveUpper` 来自 [Goldbach-Proofs 上游版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/398245e567eeb38f121d53d8fd195ac72958f396)。[本地归约源码](lean/Conjectures/Goldbach/FixedTargetSinglePrimeDoubleChen.lean)对应研究分支提交 `fb9361d3456b87fd33e90a7a7af96d6014dc194a`，本仓库只保存源码快照。
- 许可见 [Apache License 2.0](LICENSE)。本仓库用于私下复核，未经核验请勿公开推送或创建上游 PR。
