# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Malkoun’s subgroup permanent lower bound when either subgroup is trivial

## Original statement

    For every nonnegative integer $n$, let $G$ and $K$ be subgroups of the symmetric group $S_n$ on $\{1,\ldots,n\}$. Assume that at least one of $G$ and $K$ is the trivial subgroup. For a complex Hermitian positive semidefinite $n\times n$ matrix $H=(h_{ij})$, define
    
    $$f_{G,K}(H)=\sum_{\sigma\in G}\sum_{\tau\in K}\prod_{i=1}^n h_{\sigma(i),\tau(i)}.$$
    
    Does there exist, for each such $n,G,K$, a real constant $c=c(n,G,K)>0$ such that every such $H$ satisfies
    
    $$\operatorname{Re}(f_{G,K}(H))\ge c\prod_{i=1}^n h_{ii}.$$

## Source or original work

    Joseph Malkoun, Do these cousins of permanents satisfy the following inequality?, MathOverflow 456248, revision 8, October 14, 2023. Adapted under CC BY-SA 4.0.

## Definitions and assumptions

    The other subgroup is arbitrary and may also be trivial. Hermitian symmetry makes the diagonal entries real. When $n=0$, both subgroups are trivial and the empty products are 1.
