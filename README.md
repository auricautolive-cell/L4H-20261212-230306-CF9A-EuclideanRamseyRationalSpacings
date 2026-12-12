# Interval selection for rational squared ratios

## Original statement

A reduced positive fraction allows compatible spacings in the two periodic intervals exactly when the ceiling and floor bounds in equation thirteen enclose an integer. The weighted interval length bound suffices.

## Source or original work

Hei Chun Leung and Chi Hoi Yip, Avoiding short progressions in Euclidean Ramsey theory II, first arXiv edition.

## Definitions and assumptions

Dimensions, lengths, coefficients and range restrictions are quantified explicitly in the proposition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Avoiding short progressions in Euclidean Ramsey theory II

https://arxiv.org/pdf/2611.12360v1

File SHA-256: e132d466194de66f21b5642b1f19cb9f973e17471f07397ac90f4e40caab0e90

Lemma 2.6, page 5

Lemma 2.6. Let $T>0$, and let $q=a/b>0$, where $a,b$ are coprime positive integers. Suppose that $[A,B]$ and $[c,d]$ are closed intervals, with $0<A\leq B<T$. There exist $k\in\{0,\ldots,b-1\}$ and $r\in[A,B]$ such that $R=Tk+r,\qquad U=\frac{a}{b}R,\qquad U\in[c,d]\pmod{T}$ if and only if $\left\lceil\frac{bc-aB}{T}\right\rceil\leq\left\lfloor\frac{bd-aA}{T}\right\rfloor.$ In particular, such $R,U$ exist whenever $a(B-A)+b(d-c)\geq T.$
