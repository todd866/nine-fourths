# What the centraliser test excludes

For the [independent bracket question](OPEN-RESULTS.md#1-the-side-of-the-product-inside-the-bracket-question-qhalf-of-the-note), the largest positive side passing the centraliser test alone is $N-1$ for every $N\ge 2$ over $\mathbb Q$. Thus this test cannot improve the existing upper bounds. At $N=1$ no positive side passes.

## Necessity and its limit

Suppose $\psi([P(X),Q(Y)])=XY$. If $P(X)$ commutes with the entire image of $Q$, put $Y=I_m$ to obtain $X=0$. Interchanging roles gives the other implication. Hence both maps are injective, and their images $U,V$ satisfy $U\cap V'=V\cap U'=0$, where the prime denotes the centraliser. At $m=N$ both images would be the full matrix space, which contains the scalar identity. Larger sides already fail injectivity.

Conversely, **for the two intersection tests alone**, let $2\le m<N$. Choose a traceless diagonal $D$ with distinct entries and a strictly upper shift $S$ with every first superdiagonal entry nonzero. Take $U=V$ spanned by $D,S$ and any $m^2-2$ off-diagonal matrix units other than $E_{12}$. There are enough such units since $m\le N-1$. The diagonal and the $(1,2)$ entry certify independence of the two generators modulo the added units. A matrix commuting with $D$ is diagonal. Commuting also with $S$ forces adjacent entries equal. The only traceless scalar over $\mathbb Q$ is zero. This proves the test passes. Indeed these particular equal images cannot realise the product, since $P(I_m)=Q(Y)$ for some nonzero $Y$ would imply $Y=0$.

At $m=1$ take $P(x)=xE_{12}$ and $Q(y)=yE_{21}$ and read the $(1,1)$ entry. This gives the actual product.

## Positive product sides through order eight

| N | Largest passing both intersections | Constructed | Open under these bounds | Excluded |
|---:|---:|:---|:---|:---|
| 1 | none | none | none | ≥1 |
| 2 | 1 | 1 | none | ≥2 |
| 3 | 2 | 1–2 | none | ≥3 |
| 4 | 3 | 1–2 | 3 | ≥4 |
| 5 | 4 | 1–3 | 4 | ≥5 |
| 6 | 5 | 1–3 | 4 | ≥5 |
| 7 | 6 | 1–4 | 5 | ≥6 |
| 8 | 7 | 1–4 | 5, 6 | ≥7 |

[The bracket with independent arguments, parts (a)–(c)](../note/note.tex#L758-L851) supplies the constructions and both inequalities $m^2\le N^2-N$ and $2m^2-m\lfloor m/2\rfloor\le N^2-1$. The side script verifies the product on all matrix-unit pairs at $N=2m-1$. Pad the input matrices with zeros in the larger ambient algebra and crop before decoding. Smaller product sides follow by padding the factors and cropping the output. The family script checks a separate construction for selected $(p,k)$ with $k\ge p^3$. Its first $p=2$ case has $N=18$. Neither script exhausts possible encoders.

## Reproduce

From the repository root with Python 3 and assertions enabled, run

```sh
python3 checks/verify_bracket_side.py
python3 checks/verify_bracket_family.py
python3 checks/verify_bracket_family.py --selftest
python3 checks/verify_bracket_centraliser.py | diff -u checks/bracket_centraliser.txt -
```

The last script uses rational spin matrices and elimination from the existing one-evaluation check. For each candidate below $N$, it stacks the commutators of each basis element with the first two generators of the opposite space (one at side one). Row rank $m^2$ in each direction certifies the two zero kernels. The excluded column comes from the proved inequalities, never from failure to find a witness.
