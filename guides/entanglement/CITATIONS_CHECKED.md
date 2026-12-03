# Citation audit

On 3 December 2026, every DOI in `references.bib` was requested from the Crossref REST API using `User-Agent: citation-check/1.0`. All requests in this worktree failed DNS resolution before receiving an HTTP response. The table records the fallback DOI and title checks against publisher pages or bibliographic records. Rows marked † also appear in the repository’s [earlier Crossref audit](../../biosystems-whole/REFERENCES_CHECKED.md).

The bibliography contains no arXiv identifiers. No references were dropped.

| BibTeX key | DOI | Evidence |
| --- | --- | --- |
| `busch2003quantum` | `10.1103/PhysRevLett.91.120403` | [Publication record](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.91.120403) |
| `chen2010tensor` | `10.1103/PhysRevLett.105.200501` | [Publication record](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.105.200501) |
| `chitambar2008tripartite` | `10.1103/PhysRevLett.101.140502` | [PubMed](https://pubmed.ncbi.nlm.nih.gov/18851511/) † |
| `dur2000three` | `10.1103/PhysRevA.62.062314` | [Publication record](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.62.062314) |
| `einstein1935quantum` | `10.1103/PhysRev.47.777` | [Publication record](https://journals.aps.org/pr/abstract/10.1103/PhysRev.47.777) |
| `frisch1995turbulence` | `10.1017/CBO9781139170666` | [Publication record](https://www.cambridge.org/highereducation/books/turbulence/FD8C5E35E5F1CA850E017461942A59AC) † |
| `greenberger1989going` | `10.1007/978-94-017-0849-4_10` | [Publication record](https://link.springer.com/chapter/10.1007/978-94-017-0849-4_10) |
| `hoppe1989diffeomorphism` | `10.1142/S0217751X89002235` | [Indexed metadata](https://eurekamag.com/research/083/121/083121677.php) |
| `kolmogorov1991local` | `10.1098/rspa.1991.0075` | [CiNii](https://cir.nii.ac.jp/crid/1361137045865649664) † |
| `modin2019lie` | `10.1007/s10208-019-09428-w` | [Publication record](https://link.springer.com/article/10.1007/s10208-019-09428-w) |
| `modin2026twodimensional` | `10.1007/s00205-025-02154-4` | [Publication record](https://link.springer.com/article/10.1007/s00205-025-02154-4) † |
| `burgisser1997algebraic` | `10.1007/978-3-662-03338-8` | [Publication record](https://link.springer.com/book/10.1007/978-3-662-03338-8) † |
| `strassen1969gaussian` | `10.1007/BF02165411` | [Publication record](https://link.springer.com/article/10.1007/BF02165411) † |
| `strassen1973vermeidung` | `10.1515/crll.1973.264.184` | [Publication record](https://www.degruyterbrill.com/de/document/doi/10.1515/crll.1973.264.184/html) † |
| `strassen1983rank` | `10.1016/0024-3795(83)80041-X` | [Publication record](https://www.sciencedirect.com/science/article/pii/002437958380041X) † |
| `winograd1971multiplication` | `10.1016/0024-3795(71)90009-7` | [Publication record](https://www.sciencedirect.com/science/article/pii/0024379571900097) † |
| `zeitlin1991finite` | `10.1016/0167-2789(91)90152-Y` | [Publication record](https://www.sciencedirect.com/science/article/pii/016727899190152Y) † |
| `zeitlin2004self` | `10.1103/PhysRevLett.93.264501` | [Publication record](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.93.264501) † |

## Corrections

- `openai2026ninefourths` now links directly to the verified preprint and formalisation. The guide uses the exponent as a hypothesis. The preprint has no DOI or arXiv identifier in the bibliography. [OpenAI’s preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026)
