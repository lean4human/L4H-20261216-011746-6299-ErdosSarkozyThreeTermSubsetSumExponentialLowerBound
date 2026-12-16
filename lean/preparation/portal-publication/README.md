# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does the Erdős–Sárközy threshold for avoiding three-term progressions in subset sums have a base-three exponential lower bound?

## Original statement

    For each positive integer $n$, let $g_3(n)$ be the least positive integer $N$ for which there is an $n$-element set $A\subseteq\{1,\ldots,N\}$ whose subset sums contain no nonconstant three-term arithmetic progression.
    
    Is there a single real constant $c>0$ and a positive integer $n_0$ such that
    $$
    g_3(n)\ge c\,3^n
    $$
    for every integer $n\ge n_0$?

## Source or original work

    Paul Erdős and András Sárközy, Arithmetic progressions in subset sums, Discrete Mathematics 102 (1992), 249–264, Section 3 as located by Simone Costa. The exact three-term subquestion appears in Thomas F. Bloom’s Erdős Problems, Problem 817, and in Costa’s version 1, page 1. The original journal page and wording remain to be checked.

## Definitions and assumptions

    For a finite set $A$ of positive integers, its subset sums are the set $H(A)=\{\sum_{a\in B}a:B\subseteq A\}$, including $0$ from the empty subset. Three values $x<y<z$ in $H(A)$ form a nonconstant three-term arithmetic progression if $x+z=2y$. For every $n\ge 1$, the set $\{1,3,\ldots,3^{n-1}\}$ is admissible. Its subset sums have only zero and one as ternary digits, and the progression equation would force the three sums to agree digit by digit.

## Source attribution

Authors: Paul Erdős, András Sárközy

Location: Discrete Mathematics 102 (1992), Section 3, as located by Costa, arXiv:2609.06303v2, page 1. The exact three-term subquestion is stated in Bloom’s Erdős Problems, Problem 817, and explicitly attributed to Erdős and Sárközy in Costa’s version 1, page 1. Original journal page and wording are unverified.

Paul Erdős and András Sárközy posed the problem with nonempty subset sums. Thomas F. Bloom’s index records the precise three-term question with the empty sum included. Simone Costa’s 2026 version 1, Corollary 1.2, answers that question negatively. His version 2, Theorem 1.1, gives a stronger upper bound for all sufficiently large sizes. Costa’s Zenodo deposit contains a Lean certificate for the qualitative negative answer.

Previous manuscript commit: `8251f57b1cc1a8d5c7717a37b21a59f21bd3e90c`

## 中文题名

埃尔德什—萨尔克齐问题中，子集和避开三项等差数列的最小区间上端是否有以三为底的指数下界？

## 中文题面

对每个正整数 $n$，定义 $g_3(n)$ 为满足下列条件的最小正整数 $N$。存在一个 $n$ 元子集 $A\subseteq\{1,\ldots,N\}$，其子集和中没有非平凡的三项等差数列。

是否存在一个统一的实常数 $c>0$ 和一个正整数 $n_0$，使每个整数 $n\ge n_0$ 都满足
$$
g_3(n)\ge c\,3^n
$$
？

## 中文假设

设 $A$ 为有限正整数集。它的子集和组成集合 $H(A)=\{\sum_{a\in B}a:B\subseteq A\}$，其中包括空子集的和 $0$。若 $H(A)$ 中的三个数 $x<y<z$ 满足 $x+z=2y$，则它们构成非平凡的三项等差数列。对每个 $n\ge 1$，集合 $\{1,3,\ldots,3^{n-1}\}$ 都满足回避条件。它的每个子集和在三进制中只含数字零和一，等差关系逐位成立时会迫使这三个和相同。

## 中文来源说明

Paul Erdős 与 András Sárközy，《Arithmetic progressions in subset sums》，Discrete Mathematics 102（1992），249–264 页。Simone Costa 将原问定位到第 3 节。三项精确子问见 Thomas F. Bloom 的 Erdős Problems 第 817 题及 Costa 第一版第 1 页。原刊的具体页码与原句仍待核对。
