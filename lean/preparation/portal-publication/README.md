# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s highest-bit recurrence conjecture for inverse Gray code (OEIS A006068)

## Original statement

    Let $a$ be the sequence A006068 given by the XOR recursion below. Show that $g(a(n))=n$ for every $n\in\mathbb{N}$ and that $a(0)=0$. Kurkov’s conjecture is that for every positive integer $n$,
    $$
    a(n)=a\bigl(c(n)-m(c(n))\bigr)+m(n).
    $$

## Source or original work

    Mikhail Kurkov, conjecture in the FORMULA field of OEIS A006068, 9 September 2023.

## Definitions and assumptions

    Here $\mathbb{N}=\{0,1,2,\ldots\}$ and $\oplus$ denotes bitwise exclusive OR. The binary-reflected Gray encoding is $g(x)=x\oplus\lfloor x/2\rfloor$. Set $a(0)=0$ and, for $n>0$, set $a(n)=n\oplus a(\lfloor n/2\rfloor)$, the recursive form of Hanna’s XOR formula.
    
    For $t>0$, let $m(t)=2^{\lfloor\log_2 t\rfloor}$, the largest power of two at most $t$ (A053644). Then $t-m(t)$ clears the leading binary bit of $t$ (A053645). Let $c(n)$ flip the second bit from the left in the binary expansion of $n$, with $c(0)=0$ and $c(1)=1$ (A063946). Thus $c(n)>0$ for every $n>0$.
