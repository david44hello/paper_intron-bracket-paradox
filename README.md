# DNA Language Models Invert Human Splicing Wiring via Protein-Coding Grammar

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 18, 2026 UTC; This version: December 20, 2026 UTC; wording update, mathematics and Lean source unchanged from `v1`)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25454527](https://doi.org/10.5281/zenodo.25454527) · [Zenodo (`v1`): 10.5281/zenodo.25364039](https://doi.org/10.5281/zenodo.25364039) · [latest version: 10.5281/zenodo.25364038](https://doi.org/10.5281/zenodo.25364038)  
**Lean 4 formalization (`v1`/`v2`, unchanged):** https://github.com/david44hello/paper_intron-bracket-paradox/tree/v1/lean

[Read the v2 paper](paper/intron_bracket_paradox_v2.pdf) · [v2 LaTeX source](paper/intron_bracket_paradox_v2.tex) · [Companion replay archive](companion_archive.tar.gz)

## Abstract

Unsupervised multi-species DNA language models trained solely by evolutionary sequence likelihood predict splice-site mutations accurately, yet whether they learn vertebrate exon-definition coupling or an inverted coding-context statistical grammar remains open. We evaluate paired within-family splice-site perturbation couplings (`J_int` across introns versus `J_ex` across exons) and in-silico spacer titrations across four model families—autoregressive (Evo 2 7B, Evo 2 7B-base), bidirectional masked (NT-v2-500M), splice-annotation-supervised (SpliceAI-10k), and RNA-usage-supervised (Pangolin-10k)—across 1,295 frozen genomic and clinical records (1,080 templates on Evo 2 7B) spanning nine eukaryotic species. Under a strict common-edge mask on 471 paired human hg38 loci (184 coding, 132 non-coding independent genes), both unsupervised DNA language models couple splice sites strongly across coding introns (Evo 2 7B: gene-level paired median `J_int − J̄_ex = +22.20` nats, 95% CI `[19.74, 24.26]`, `p = 2.20 × 10⁻²⁹`, 93.5% positive, persisting across 4.5–8.6 kb introns; NT-v2-500M: `+1.037`, `p = 2.83 × 10⁻²²`; both persisting across 2.5 kb native intronic spacers). On the identical 184 coding genes, both splicing predictors invert to across-exon coupling (Pangolin-10k: `+0.238`, `p = 4.58 × 10⁻²⁸`; SpliceAI-10k: `+0.097`, `p = 5.25 × 10⁻²⁶`), yielding simultaneous gene-level inversion between Evo 2 7B and Pangolin-10k on 89.1% (164/184, binomial `p = 2.58 × 10⁻²⁹` vs. 50%). Single-nucleotide attribution of Evo 2 7B across all 339 unfiltered coding introns places 0.49% of signed net coupling on the 2-bp 3' acceptor AG versus 94.70% inside downstream coding codons (95.6% upstream on the antisense strand). On non-coding UTR/lncRNA genes, the well-powered common one-edge stratum (`n = 111` genes) shows no polarity in Evo 2 (`−0.203`, `p = 0.359`) or NT-v2 (`−0.013`, `p = 0.544`; the `n = 21` two-edge stratum is underpowered for Evo 2, CI `[−0.354, +7.360]`), while Pangolin-10k and SpliceAI-10k retain strong across-exon coupling (`p ≤ 1.91 × 10⁻⁶`). Under human spacer titrations, both splicing predictors progressively attenuate intron coupling across 320–450 bp and exon coupling under expansion to 702 bp, whereas Evo 2 7B stays locked across human introns. Across 303 RNA-seq-validated human splice mutations, Evo 2 7B assigns larger drops to intron retention than exon skipping within canonical ±1, ±2 SpliceVault sites (`AUROC = 0.248`, `p = 3.16 × 10⁻³`), whereas across-exon partner collapse separates exon skipping from intron retention across all 82 canonical variants (`0.831–0.840`; gene-grouped CV TOPO+Geom `0.849` vs. geometry `0.747` and Evo 2 `0.725`, exploratory with overlapping CIs) and the strictly within-±5 kb subset (`n = 73`, zero structural zeros: `0.812–0.838`; CV `0.829` vs. `0.762` and `0.723`). We test sufficiency empirically with a zero-neural-parameter 43-state Bayesian gene HMM. On the mathematical side, we formalize this mechanism via an exact two-parse marginalization identity with a sharp `2 ln 2` envelope bound and spatial-decomposition and partition-invariance theorems. The main results are verified in Lean.

## Lean 4 Formalization

The main results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32` (Lean source in [`lean/`](lean/), byte-identical to `v1`). Specifically, Theorem 2.1, Remark 2.2, Corollary 2.3, Proposition 2.4 (independent sites, positive background), Corollary 2.5, and the foundational spatial-decomposition and partition-invariance identities are proved unconditionally in Lean 4 from Lean's three standard axioms. The dependent-emission aside in Proposition 2.4, the 43-state HMM experiment, the empirical genomic and clinical benchmarks, and the open questions lie outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## Reproducing the analyses

The companion replay archive [`companion_archive.tar.gz`](companion_archive.tar.gz) (SHA-256 `be1acbc4535cb72778c60aeb30a134955f4d4a05b14e4f679fdb8ac51f851530`) holds the frozen per-locus and per-SNV score tables, the strict four-model common-edge mask, the `NT-v2-500M` window-cropping and gene-level bootstrap scripts, the Section 2 numerical verification and 43-state Bayesian gene HMM scripts, the vector PDF figures, and the end-to-end verification suite `replay_all_checks.py`. Its README refers to this paper by its working title, *The Intron-Bracket Paradox*.

```sh
sha256sum companion_archive.tar.gz   # expect be1acbc4535cb72778c60aeb30a134955f4d4a05b14e4f679fdb8ac51f851530
tar -xzf companion_archive.tar.gz
cd companion_archive
python3 replay_all_checks.py
```

These commands verify internal file hashes, Section 2 numerical checks, exact 43-state HMM output, and all downstream tables and clinical AUROC benchmarks from the frozen score tables. Raw genome acquisition, neural model weights, fresh GPU inference, bootstrap CI resampling, and PDF figure rendering lie outside the automated replay scope.

## License

- **Manuscript, LaTeX source, figures and companion replay archive (`paper/`, `companion_archive.tar.gz`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (26 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:35:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
