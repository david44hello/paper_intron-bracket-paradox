# Kernel axiom audit

Lean reported dependencies for 20 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IntronBracket.cor_2_3_cryptic_det` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.cor_2_3_cryptic_witness` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.cor_2_3_ratio_bounds` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.cor_2_5_causal_vanishing` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.eq_3_spatial_decomp` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.prop_2_4_coding_barrier` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.prop_2_4_exon_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.prop_2_4_kl_nonneg` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.rem_2_2_R_gt_one_witness` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.rem_2_2_ablation_dep_det` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.sec_2_2_norm_invariance` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part2_exp_decay` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part2_non_onesided` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part2_sharpness` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part2_signed_error` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_part2_uniform_bound` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_regime_III` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_regime_IV` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IntronBracket.thm_2_1_regimes_I_II` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
