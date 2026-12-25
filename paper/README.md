# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact arithmetic and numerical computations for HessianRigidity. | Sections 1, 2, 5, 7 | 5 s |
| `paper/figures/make_architecture.py` | Generate proof architecture diagram mapping sections to Lean 4 theorems C1-C8. | not named in the text | 141 s |
| `paper/figures/make_cluster.py` | Generate Figure 3: Cayley disk cluster exclusion zone and dispersed-root scaling. | not named in the text | 24 s |
| `paper/figures/make_hero.py` | Generate Page-1 hero figure: (n, s) admissibility phase diagram and polar Hessian profiles. | not named in the text | 26 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-25-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `14b43f547eb07ea1bf8375ac4a01ec5a5a3334efc7b43b9efd3887b0a21432db`; of this copy: `b9beb9e0109273d9c581d24ecd9727c2fe09320543b73541824d1749587a26b2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
