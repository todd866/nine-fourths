# What the pairs leave out: heart, brain, chromosome

A pairwise record (coherence between two electrodes, a Hi-C contact map) is a record of a larger whole. How much of the
joint does it leave out? Scripts: [`tools/loops`](../tools/loops). Run from a directory holding `data/` and `out/`.
Exploratory; analyses were chosen while looking at the data.

## Heart: loops among three sites

Data: [PhysioNet iafdb](https://physionet.org/content/iafdb/1.0.0/), five bipolar sites in the right atrium, 8 patients,
32 recordings. The test is the one in the BioSystems draft: within an episode multiply the three coherencies round a
triangle, then average with sign. Control: every site is a fixed filter of ONE real electrode (its real delays, waveform
and drift) plus independent noise with the residual's spectrum.

| | recordings | one-driver control |
|---|---|---|
| loop phase more than 3 se from zero, share of 320 triangles | 0.19 | 0.01 |
| differs from the loop of the averaged pairs by more than 3 se | 0.19 | 0.01 |

The typical loop is small (median 2.9 degrees; 2.2 in the control) and is resolved mainly in long or highly coherent
recordings. Triangles in one recording are not independent. One driver with fixed delays does not explain these
recordings. The second row is not evidence of a relation beyond the pairs: see the EEG control below. A far-field signal from the ventricles is a possible second source and has not been removed.

**What failed.** The unsigned form (loop strength within episodes) is above zero in 32 of 32 recordings, but the one-driver
control gives as much or more (mean 0.066 against 0.035). It tracks coherence (r = -0.90), and flutter does not differ
from fibrillation once coherence is held fixed. Do not use it. More loops are resolved in flutter than in fibrillation
(0.37 against 0.09), but the precision differs too, and there are 2 flutter patients.

## Brain: does pacing from outside make loops fade?

Data: [PhysioNet mssvepdb](https://physionet.org/content/mssvepdb/1.0.0/) experiment 1, 11 people, 19 scalp sites. Each 5 s window of
flickering light (6.7 to 12 Hz) is compared with the 5 s of rest after it, at the flicker's frequency, 69 to 115 pairs a person.
Squared loop, debiased by split halves, x1000. The injected clock is one rhythm with the flicker response's own size and
delays, at a random phase, added to the real rest recording.

| | flicker | rest | rest + injected clock | flicker lower than rest |
|---|---|---|---|---|
| loop, average reference | 3.5 | 1.7 | 3.7 | 3 of 11 people, p = 0.08 |
| loop, mastoid reference | 3.8 | 1.2 | 3.0 | 3 of 11, p = 0.07 |
| loop 1.6 Hz away, average reference | 2.8 | 3.1 | | 7 of 11, p = 0.70 |
| differs from averaged pairs, average reference | 30.8 | 18.4 | 28.7 | 3 of 11, p = 0.05 |

- The loop does not fade under pacing. If anything it rises at the paced frequency.
- Adding an unrelated clock to rest does the same (p = 0.02 and 0.005 against rest), and flicker cannot be told from it.
  Flicker looks like one more rhythm beside the ones already there, and nearby frequencies do not change.
- The "differs from averaged pairs" measure rises with the injected clock too, so it does not isolate a relation beyond pairs.
- Scalp channels share sources and a reference, so absolute loop sizes mean little here. A case where pacing captures the
  whole tissue (a paced heart) is still untested.

## Chromosome 21: three-way contacts

Data: [Su et al. 2020](https://zenodo.org/records/3928890), IMR90 cells, 7,185 traced copies and 4,357 in a separate
experiment, 67 sites of 500 kb. Models are fitted on the first and scored on the second. The average pair map is the same
in every model; contact means the nearest 8% of pair distances, with each pair's frequency matched.

| model | three-way contacts, data / model | held-out gain, bits per chromosome (second experiment) |
|---|---|---|
| pair map only (one Gaussian chain) | 1.38 ± 0.04 | 0 |
| + one number per chromosome, its overall size | 1.20 ± 0.04 | 11.5 ± 0.7 |
| + 2 hidden shapes | 1.20 | 14.2 ± 0.8 |
| + 4 hidden shapes | 1.17 | 15.4 ± 0.8 |

- The pair map already says WHERE three-way contacts are (r = 0.97 with the measured triple map). It misses how MANY.
- About half of the missing part is one shared number, how open the whole chromosome is. Hidden shapes add little.
- That number goes with transcription: more open copies have a larger share of 80 genes on, r = 0.16 ± 0.01 and
  0.19 ± 0.02 in the two experiments, 0.19 and 0.22 with detection, depth and imaging order fixed, and 0.13 within G1.
  Which causes which is not shown.
- Left over: about 17-20% of three-way contacts. The model is Gaussian, so short-range structure or localisation
  error could supply it.
