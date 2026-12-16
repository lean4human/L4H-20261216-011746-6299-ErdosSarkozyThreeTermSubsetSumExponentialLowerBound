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
