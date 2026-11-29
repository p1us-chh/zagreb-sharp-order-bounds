# Zagreb 不等式反例的二部与无桥精确阶数

Haohe Chen

[![v1.0.0 的 DOI 10.5281/zenodo.24661969](https://zenodo.org/badge/DOI/10.5281/zenodo.24661969.svg)](https://doi.org/10.5281/zenodo.24661969)

研究对象为有限连通简单无向图，且 $\delta=2,\ \Delta=5$。记 $M_1=\sum_v d(v)^2$、$M_2=\sum_{uv\in E}d(u)d(v)$、$D=mM_1-nM_2$。全文只把 $D>0$ 计作违反。最小二部反例为 **73 阶**，从 73 起的每一个整数阶数都有平面二部反例。对二部图再要求无桥或 2-顶点连通，最小阶数同为 **93**。

[完整英文证明](proofs/manuscript.md) · [审稿 PDF](proofs/manuscript.pdf) · [独立 TeX 源码](proofs/manuscript.tex) · [英文主页](README.md) · [逐项文献核查](proofs/priority.md)

| 附加要求 | 精确最小阶 | 显式边表 | 见证的 $D$ |
|---|---:|---|---:|
| 一般连通图 | 46 | [67 条边](witnesses/graph46.edges) | 2 |
| 平面图、无三角形图，或两者同时成立 | 46 | [同一见证](witnesses/graph46.edges) | 2 |
| 二部图、平面二部图 | 73 | [107 条边](witnesses/graph73.edges) | 2 |
| 无桥图，即 2-边连通 | 62 | [91 条边](witnesses/bridgeless62.edges) | 2 |
| 2-顶点连通图 | 87 | [127 条边](witnesses/biconnected87.edges) | 1 |
| 无桥二部图、2-顶点连通二部图 | 93 | [136 条边](witnesses/biconnected_bipartite93.edges) | 3 |

全部极小见证同时平面、无三角形。46 阶一般极值图的度三点集只有一条 $23$ 边通向外部。73 阶二部极值图中，度二与度五点的并集只有一条 $24$ 边通向外部。这两条受迫边都是桥。62 阶无桥极值图只有一个四度点，删去它就会分离三度点和其余点。

## 下界与构造

按十种无向边型展开 $60D$，唯一正项为 $2e_{25}e_{33}$。其余类型的权重依次为 $w_{22}=100,w_{23}=30,w_{24}=5,w_{34}=14,w_{35}=48,w_{44}=70,w_{45}=143,w_{55}=256$。令 $W=\sum w_t e_t$，严格违反必有 $4W<3n$。因此在 $n\le93$ 时，除 $25,33$ 外最多只要考虑 $23,24,34,35$ 四种。握手整除、度类割至少两条边，以及二部图的模 3 恒等式，将无桥问题化成六个整数模式。手稿的表 1 给出每一行的平移量和极小值，逐行只需代入 $u=1,\ldots,7$。

模 3 条件来自左右两侧三度点的度和之差。每条 $33$ 边两侧各贡献一次，因而离开三度点集的边有 $h_L-h_R=3(|L_3|-|R_3|)$。87 阶首个 2-顶点连通边型有两条 $23$ 边。若能二染色，这两条边必须异向，使左侧二度点与右侧五度点的并集出现单边割。这排除了该边型给出无桥二部反例的可能。

构造从一个环开始，把第 $i$ 条边替换为 $2+(i\bmod2)$ 条长度为二、内部点互异的路。62 阶图把修改后的环与棱柱在一点粘合。87 和 93 阶图则各删去两块中的一条边，再用两条边交叉连接四个端点。这个操作保持 2-顶点连通和平面性。对 93 阶图可选取两个二部块，使接合后依然可二染色。

对存在谱，用一条长度二的路将奇数个环上原点接到一个三正则平面二部块。有适合任意所需偶数阶的三正则块。两种参数分别给出

$$
n=73+2t,\quad D=2+3t,\qquad
n=74+2t,\quad D=2+2t\qquad(t\in\mathbb Z_{\ge0}).
$$

所以一般二部与平面二部的完整谱都是 $\{73,74,75,\ldots\}$，最小最终阈值 $N_0=73$。两条数列之间没有缺阶。[奇阶首例](witnesses/graph73.edges) · [偶阶首例](witnesses/graph74.edges)

## 复现与文件

Lean 4.36.0 证明覆盖五个精确最小阶、三条受迫桥或割点结论，以及五份指定边表的存在性。所有下界对任意有限顶点类型成立。安装 elan 和 Python 后，在仓库根目录运行下列命令，可从干净的项目编译输出重新验证九项定理。[形式化定理与源码索引](lean/README.md) · [发布构建日志](lean/build.txt)

~~~sh
python lean/scripts/replay.py
~~~

安装 Python 3.12 或更高版本及 uv 后，在仓库根目录运行

~~~sh
uv run scripts/reproduce.py
~~~

一键程序在临时目录重新生成全部结果和原始边表，按字节比对仓库文件。两种不互相导入的枚举分别从度计数和二次型出发，在 6 到 115 的全部 110 个阶数、七列条件上直接逐表比较完整的十边型整数列表、计数和 SHA-256。连通、无桥和无割点列表示对应的度类或带颜色度类必要条件。精确上界由实图达到。脚本还把极小表逐项与独立读取边表得到的边型比对。

~~~sh
python scripts/search.py --limit 115 --out search-local.json
python scripts/check_bound.py --limit 115 --compare search-local.json
uv run scripts/verify_all.py
python scripts/make_witnesses.py --order 111 --out-dir build
uv run scripts/verify_all.py --file build/graph111.edges
~~~

独立验证器先检查连续顶点编号、自环、重边和连通性，再重算度、边型及 Zagreb 指数。每一条边和每一个顶点都实际删除并检验余图连通性，并与桥、割点算法交叉核对。二部见证附实际染色及两侧度计数，其余见证附奇圈。平面性附顺时针邻点表、面数及欧拉等式核验。共检查 47 份图、6,387 次删边、4,330 次删点。[逐阶搜索数据](witnesses/search.json) · [逐图原始验证与嵌入证书](witnesses/verification.json)

原始边表位于 [witnesses/](witnesses/)，程序位于 [scripts/](scripts/)，旧阶段八份文件原样归档在 [archive/phase2/](archive/phase2/)。原有 46、73 阶边表字节级保留。研究稿和优先权记录位于 [proofs/](proofs/)。装有 pdfLaTeX 时，可用 `uv run scripts/typeset.py` 从 Markdown 重新排出 TeX 和 PDF。仓库引用与许可见 [CITATION.cff](CITATION.cff) 和 [MIT](LICENSE)。

## 引用软件版本

Chen, H. (2026). *Sharp order bounds for bipartite and bridgeless Zagreb counterexamples* (v1.0.0) [计算机软件]. Zenodo. [DOI 10.5281/zenodo.24661969](https://doi.org/10.5281/zenodo.24661969)

~~~bibtex
@software{chen2026zagreb,
  author    = {Chen, Haohe},
  title     = {Sharp order bounds for bipartite and bridgeless {Zagreb} counterexamples},
  year      = {2026},
  version   = {v1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24661969}
}
~~~

## 文献范围与优先权

Ghalavand 提出一般连通最小阶问题。Husain 已给出一般阈值 46、唯一极值边型和从 46 起的全阶存在性，其附件也已说明 46 阶必有桥，并由旧方法给出 115 阶及自 127 起的上界。其换边可以保持二部性和 2-顶点连通性。Schubr 的手稿给出自 46 起的平面谱及 46 阶桥分解。在核查的三份工作中，没有找到本文的二部、无桥精确阈值或从 73 起的平面二部精确谱。这里对新颖性的判断限于已核查的来源。[Ghalavand](https://doi.org/10.46793/match.96-2.04725) · [Husain](https://github.com/adnanrh/experiment-004-zagreb-indices/tree/d370bd622922b91a90ff863e8030bc0ef8907127) · [Schubr](https://research.luminaryoddities.org/counting-smallest-counterexamples-zagreb-index-inequality/v/1/files/Zagreb_Inequality_Smallest_Counterexamples.pdf)
