# Theorem A | proof and statement map

Martin Ollett, 20 December 2026. Lean verification developed with OpenAI Codex.
This note covers only the packing theorem in Sections 1-3 of the contact-packing manuscript.

## Statement

Let $F$ be algebraically closed of characteristic zero or of prime characteristic $p>n$, with $n\ge4$.
At any one $q\in F$, let $K$ count distinct $a\in F$ at which $P_n(X,q)$ has multiplicity exactly two. Then

$$
8K\le3n+2,\qquad q=0\ \Longrightarrow\ 8K\le3n,
$$

and $K=\lfloor n/2\rfloor$ if and only if $n=5$, $\operatorname{char} F=53$ and $q^3=-1$.
There is no reality condition on $q$. For polynomials over a smaller field, take $F$ to be its algebraic closure. The count is not restricted to rational points.

[TheoremA.lean](TheoremA.lean) states this as **Packing.theoremA**. Its set is defined using Mathlib's polynomial root multiplicity. The theorem asserts finiteness before giving the cardinality bounds. **Packing.complex_A** states the complex specialization on the original A8 polynomial, including strict non-packing in every degree under consideration.

## 1. The polynomial and the count

[PackFamily](PackFamily.lean) specializes the unmodified A8 polynomial Census.Q to cubic parameter $1/4$. Equivalently, start at $1,X,X^2+2q$ and use

$$
P_{j+1}=XP_j+2jqP_{j-1}+j(j-1)P_{j-2}/4 \qquad (j\ge2).
$$

This is the recurrence of Section 1, with the same normalization as the coefficient of $w^3/12$ in the exponential phase. The complex bridge is an equality of polynomials in Lean. In finite characteristic the recurrence is the formal definition; there is no assumption of an infinite exponential series over that field.

The proof derives the Appell derivative rule and the polynomial differential equation
$O=P'''+3tP''+4XP'-4nP=0$, with $t=8q/3$. Three consecutive polynomials cannot vanish at once, since all required indices and 4 are invertible. Thus at every common zero of $P,P'$, the second derivative is nonzero.

[PackBase](PackBase.lean) forms the finite set of common zeros and the monic product $A$ of the corresponding distinct linear factors. Its degree is their count. At any such zero $A'$ is nonzero. [PackBoundary](PackBoundary.lean) factors $P=A^2 B$ by successive divisibility at those points. [PackCount](PackCount.lean) identifies this set with the multiplicity-two roots. Its **gcd_count** proves that $K$ equals the degree of the Euclidean gcd of $P,P'$. A further nonconstant factor of that gcd after removing $A$ would have a root and would force $P''=0$ there.

## 2. Two divisions

Define
$$
H=2PP''-(P')^2+2tPP'+(4X-2t^2)P^2,\qquad
L=4+8n+8tX-4t^3 .
$$
The exact identity $H'+2tH-LP^2=2PO$ gives the first lift. Start with $A\mid H$. If $H=A^j V$ for $1\le j\le4$, cancel $A^{j-1}$ in the polynomial ring and evaluate at a contact. Then $jA'V=0$ there, so $A\mid V$. Thus $H=A^5 D$. This uses no inverse of 5, even in characteristic 5.

Remove $A^4$ in the boundary identity **before differentiating** to get the polynomial equality
$$
E=5A'D+AD'+2tAD-LB^2=0.
$$
[PackSecond](PackSecond.lean) uses $U=BA''+(B'+tB)A'$ and
$W=6LBD'-3tLBD-15LB'D-5L'BD$.
The following identities are checked by evaluation at every root of $A$:

$$
O\equiv6A'U,\qquad
A'W\equiv L(BE'-5DU-2B'E)-L'BE\pmod A .
$$

Consequently $U$ and then $W$ vanish on all these roots. No quotient by $L$ or $D$ is taken. This proves $A\mid W$, even when either auxiliary polynomial vanishes at a contact.

## 3. The zero-heat branches

[PackDegree](PackDegree.lean), [PackZero](PackZero.lean) and [PackBound](PackBound.lean) give
$\deg H=2n+1$, so $\deg D=2n+1-5K$ and $\deg B=n-2K>0$. At $n=4$ the first bound $5K\le2n+1$ suffices, including characteristic 5.

- If $t\ne0$, the term $-3tLBD$ has strictly larger degree than the rest. Hence $K\le1+\deg B+\deg D$.
- If $t=0$ and $L\ne0$, take a root of $B$. It cannot be a contact, since then $P''$ would vanish there. Thus $P'$ and $B'$ are nonzero and $H=-(P')^2$ forces $D\ne0$ there. The value of $W$ is $-15LB'D\ne0$. Now $K<\deg B+\deg D$.
- If $t=L=0$, then $H'=0$. Repeat the same lift for all $1\le j\le n$; every $j$ is invertible. Thus $(n+1)K\le2n+1$, giving $K\le1$. This bypasses classification of the polynomials with zero derivative.

## 4. The isolated quintic

The bounds leave only degree five for full packing. [PackFive](PackFive.lean) uses $f=P_5$ and $g=P_4=P_5'/5$. At each contact $x$ a polynomial combination of $f-xg$ and $g$ gives
$$
(73728q^6+4032q^3-54)x + 72q^2(384q^3+13)=0.
$$
Two different contacts force both coefficients to vanish. The slope excludes $q=0$. Put $u=384q^3+13$. The slope equals $(192q^3+4)u-106$. Thus $u=0$ forces $53=0$ in the field, and then $u=0$ gives $q^3=-1$.

For the converse [PackException](PackException.lean) takes $w=q^2$, so $w^3=1$ and $q=-w^2$. If $r^2=21$, then $w(-5+r)/2$ and $w(-5-r)/2$ are distinct common roots of $P_5,P_4$. This handles all three rotations. The formal proof needs algebraic closedness, not a square root in the prime field.

The result limits simultaneous contacts; it does not assert that $K\le1$ at arbitrary complex heat.
