# Citation audit

On 4 December 2026 every DOI in `references.bib` was resolved against the Crossref REST API
(`api.crossref.org/works/<doi>`), and its title, authors, journal, volume, pages and year were
compared with the entry. All records resolved.

| BibTeX key | DOI | Crossref record |
| --- | --- | --- |
| `clausius1865` | `10.1002/andp.18652010702` | Annalen der Physik 201, 353--400 (1865). Crossref numbers the volume 201. |
| `shannon1948` | `10.1002/j.1538-7305.1948.tb01338.x` | Bell System Technical Journal 27, 379--423 (1948) |
| `landauer1961` | `10.1147/rd.53.0183` | IBM Journal of Research and Development 5, 183--191 (1961) |
| `bennett1982` | `10.1007/BF02084158` | International Journal of Theoretical Physics 21, 905--940 (1982) |
| `berut2012` | `10.1038/nature10872` | Nature 483, 187--189 (2012) |
| `kullback1951` | `10.1214/aoms/1177729694` | Annals of Mathematical Statistics 22, 79--86 (1951) |
| `jarzynski1997` | `10.1103/PhysRevLett.78.2690` | Physical Review Letters 78, 2690--2693 (1997) |
| `crooks1999` | `10.1103/PhysRevE.60.2721` | Physical Review E 60, 2721--2726 (1999) |
| `sagawa2008` | `10.1103/PhysRevLett.100.080403` | Physical Review Letters 100, 080403 (2008) |
| `sagawa2010` | `10.1103/PhysRevLett.104.090602` | Physical Review Letters 104, 090602 (2010) |
| `toyabe2010` | `10.1038/nphys1821` | Nature Physics 6, 988--992 (2010) |
| `margolus1998` | `10.1016/S0167-2789(98)00054-2` | Physica D 120, 188--195 (1998) |
| `kolmogorov1991` | `10.1098/rspa.1991.0075` | Proceedings of the Royal Society A 434, 9--13 (1991) |
| `frisch1995` | `10.1017/CBO9781139170666` | Cambridge University Press (1995) |
| `bose2017` | `10.1103/PhysRevLett.119.240401` | Physical Review Letters 119, 240401 (2017) |
| `marletto2017` | `10.1103/PhysRevLett.119.240402` | Physical Review Letters 119, 240402 (2017) |
| `einstein1905` | `10.1002/andp.19053221004` | Annalen der Physik 322, 891--921 (1905) |
| `jacobson1995` | `10.1103/PhysRevLett.75.1260` | Physical Review Letters 75, 1260--1263 (1995) |
| `bekenstein1973` | `10.1103/PhysRevD.7.2333` | Physical Review D 7, 2333--2346 (1973) |
| `hawking1975` | `10.1007/BF02345020` | Communications in Mathematical Physics 43, 199--220 (1975) |
| `unruh1976` | `10.1103/PhysRevD.14.870` | Physical Review D 14, 870--892 (1976) |
| `raychaudhuri1955` | `10.1103/PhysRev.98.1123` | Physical Review 98, 1123--1126 (1955) |
| `page1993` | `10.1103/PhysRevLett.71.3743` | Physical Review Letters 71, 3743--3746 (1993) |
| `busch2003` | `10.1103/PhysRevLett.91.120403` | Physical Review Letters 91, 120403 (2003) |
| `friedmann1922` | `10.1007/BF01332580` | Zeitschrift für Physik 10, 377--386 (1922); author given as A. Friedman |
| `gibbons1977` | `10.1103/PhysRevD.15.2738` | Physical Review D 15, 2738--2751 (1977) |

## Entries without a DOI

These were not checked against Crossref because no DOI was found for them. Their bibliographic
data are taken from the repository's `docs/BRIDGES.md` or are standard.

| BibTeX key | Work | Basis |
| --- | --- | --- |
| `gibbs1902` | Gibbs, *Elementary Principles in Statistical Mechanics*, Scribner, New York, 1902 | standard |
| `mandelstam1945` | Mandelstam and Tamm, J. Phys. (USSR) 9, 249 (1945) | `docs/BRIDGES.md` |
| `desitter1917` | de Sitter, Proc. K. Akad. Wet. 19, 1217 (1917) | `docs/BRIDGES.md` |
| `navier1822` | Navier, Mém. Acad. R. Sci. Inst. France 6, 389 (1822) | `docs/BRIDGES.md` |
| `stokes1845` | Stokes, Trans. Camb. Phil. Soc. 8, 287 (1845) | `docs/BRIDGES.md` |
| `newton1687` | Newton, *Principia*, London, 1687 | `docs/BRIDGES.md` |
| `openai2026ninefourths` | OpenAI, *The matrix multiplication exponent is nine fourths*, preprint with Lean 4 formalisation, 24 November 2026 | linked repository; the guide uses the exponent as a hypothesis |
| `anthropic2026invariant` | Anthropic, *A counterexample to the invariant subspace problem on l^2*, Lean 4 formalization, 2 December 2026 | pull request page read on 4 December 2026; outside the cluster of this guide |

The bibliography names no journal as a destination for this guide and carries no preprint-server
identifiers.
