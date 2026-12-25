# N12 · Many-copy Bell nonlocality from the realignment criterion

This package accompanies the note [*Many-copy Bell nonlocality from the realignment criterion*](output/pdf/N12.pdf) ([source](N12.tex)) on [Open Quantum Problems N12](https://openquantumproblems.com/p/N12), which asks whether every entangled state becomes Bell nonlocal on finitely many copies.

The note was revised on 22 and 23 December 2026. The second revision adds Section 9.7, *The Tiles state with white noise*, with Proposition 9.15 fully proved in Lean, and a Lean proof that filtered realignment detects only entangled states. It also cites the earlier proofs of the one-copy case of Theorem 9.1 by Pullagurla and by Wildberger, and says in the introduction that only part (2) of Proposition 9.12 rests on published theorems. The first revision adds Section 9, *What Theorem A cannot reach*, with Lean proofs of everything except Remark 9.3, two paragraphs of remarks, and the rank-four case of Proposition 9.12, which rests on published theorems. It also cites Petkov's preprint, corrects one misplaced Lean citation in the proof of Proposition 8.2, and says where the Lean proof of Theorem A shows that two outcomes suffice.

- **Theorem A.** If some local filtering of a finite block of copies of $\rho$ gives an operator $\sigma$ with $\lVert\mathcal R(\sigma)\rVert_1>\operatorname{tr}\sigma$ (the realignment, or computable cross norm, criterion), then $\rho$ is many-copy Bell nonlocal. The measurements have two outcomes, and no round is discarded.
- **Theorem B.** For every $N$ there is a positive definite state on $\mathbb C^4\otimes\mathbb C^3$ with positive definite partial transpose that is local in every finite Bell experiment on up to $N$ copies and nonlocal on more: superactivation of Bell nonlocality with a bound entangled state.
- **Proposition 6.1.** The two-qutrit states $\rho_t=(\mathbb 1+t\,\Omega)/(9+21t)$, $t>2$, where $\Omega/21=\sigma_4$ is the $\alpha=4$ member of the bound entangled family of Horodecki, Horodecki and Horodecki, are positive definite and PPT, and they are many-copy Bell nonlocal. Remark 6.2 extends this to $t>(1+\sqrt7)/2$ by a closed form for $\lVert\mathcal R(\rho_t)\rVert_1$ (not formalized).
- **Proposition 8.2.** N12 holds if and only if it holds for entangled states that are positive definite and not covered by Theorem A.
- **Theorem 9.1 (added 22 December 2026).** The Choi matrix of a composition of two PPT maps never satisfies the hypothesis of Theorem A, on any number of copies and after any local filter. Some of these states are entangled, by Theorem 9.7, so Theorem A alone cannot settle N12. For one copy without filters the bound was proved earlier by Pullagurla ([Zenodo, 28 November](https://doi.org/10.5281/zenodo.24610879), Theorem 8) and, in Lean, by Wildberger ([hexagon:2612.05797v1](https://hexagonmath.org/abs/2612.05797v1)); the reduction of copies and filters to that case is new here.
- **Theorem 9.4 (added 22 December 2026).** A sharp bound for two copies of a Werner state. For $1/d<\alpha\le\tfrac12$ the entangled state proportional to $\mathbb 1-\alpha F$ is missed by the hypothesis of Theorem A on one and on two copies.
- **Theorem 9.7 (added 22 December 2026).** An explicit pair of PPT maps whose composition has an entangled Choi matrix on $\mathbb C^6\otimes\mathbb C^{10}$. This is a further counterexample to the PPT-squared conjecture, which recent preprints by OpenAI and by Correia and Faisal disproved, and the proof here does not depend on theirs. With Theorem 9.1 it gives an entangled state of full rank, with positive definite partial transpose, that Theorem A does not reach.
- **Proposition 9.9 (added 22 December 2026).** Some of the entangled states that Theorem A misses are many-copy Bell nonlocal. An explicit PPT state on $\mathbb C^6\otimes\mathbb C^{10}$, again a composition of two PPT maps, is never detected, but finitely many copies of it win a finite game with certainty that no classical strategy always wins. There is also a nonempty open set of undetected, many-copy nonlocal states of full rank with positive definite partial transpose. The proof formalizes Huff's perfect-play criterion ([hexagon:2612.02235v1](https://hexagonmath.org/abs/2612.02235v1), Corollary 16) as Lemma 9.10. For the other undetected states, including those of Theorem 9.7, we do not know.
- **Proposition 9.12 (added 22 December 2026).** Every entangled state $\rho$ with rank at most $\max\{4,\mathrm{rank}\,\rho_A,\mathrm{rank}\,\rho_B\}$ is many-copy Bell nonlocal, so a counterexample to N12 has rank at least five and larger than both local ranks. If the rank is at most three or at most a local rank, or if both local ranks are at most two (so for all two-qubit states), a direct proof shows that filtered realignment detects $\rho$. This part is in Lean and uses none of the published theorems that also imply the result. Rank four combines theorems of Chen and Đoković and of Horodecki et al. with Theorem A and Huff's criterion; for PPT states of two qutrits it is Huff's Corollary 17. There Lean covers only the last step, Huff's criterion for kernel vectors in general position.
- **Propositions 9.13 and 9.14 (added 22 December 2026): N12 is a question of stability.** Here a test is one local measurement for each party and a set of losing pairs of answers. Huff's criterion says that a state is many-copy Bell nonlocal if it never loses some test that every product state sometimes loses. Copies of any entangled state lose some test with probability at most $\delta$ while every separable state loses it with probability at least $1-\delta$, for $\delta$ as small as we like. So N12 is equivalent to a version of Huff's criterion for states that lose with probability at most a fixed $\delta<1/2$ (9.13). It would even suffice if the allowed losing probability decreased with the dimension $d$, but more slowly than every power of $d$. Allowing less than $1/(d+1)$ is of no use, because no state has such a test (9.14). Both are proved in Lean.
- **Proposition 9.15 (added 23 December 2026): the Tiles state with white noise.** Let $\rho_e=(1-e)\rho_{\mathrm{Tiles}}+e\,\mathbb 1/9$. There is a number $e_0=0.13518800904732473041772635031\ldots$ such that, for $0\le e\le1$, filtered realignment detects $\rho_e$ when $e<e_0$, and $\rho_e$ is separable when $e\ge e_0$. So $\rho_e$ is entangled exactly when $e<e_0$, and every entangled member of this family of bound entangled states is many-copy Bell nonlocal: N12 holds for the whole family. Lean proves this with $e_0$ pinned to 29 digits; the statement of `noisyTiles_threshold` allows filters on any finite number of copies, and `noisyTiles_threshold_one` says that one copy is enough. The number $e_0$ is the first coordinate of an exact zero of 29 polynomial and rational equations; the Lean kernel locates it with verified interval arithmetic (`decide +kernel`, no `native_decide`), and the separable decomposition and the contraction are built from it.

For distillable states Theorem A only reproves the results of Zhang, Wang and Chen ([arXiv:2612.26335v2](https://arxiv.org/abs/2612.26335v2)) and of Barizien, Brunner, Donnadieu and Sekatski ([arXiv:2612.24527v1](https://arxiv.org/abs/2612.24527v1)); with the contraction equal to the identity it is Lemma 3 of the latter. The note's introduction says what is new and what remains open.

## Replay

Install [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects Lean 4.33.0, and `lake-manifest.json` pins Mathlib at tag v4.33.0 (commit `db584cd6`). From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 -B check_numbers.py
python3 -B check_composition.py
python3 -B check_entangled.py
python3 -B check_perfect.py
python3 -B check_two_copies.py
python3 -B check_tiles.py
```

or, after `lake exe cache get`, `./verify.sh`, which runs the other steps. `Audit.lean` walks every declaration of the package, private ones and generated helpers included. It fails if any of them depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, then prints the axioms of the theorems in the table below. The expected output is in [output/verification.txt](output/verification.txt). The six scripts need Python 3.9 or later. All but `check_tiles.py` need numpy, and `check_two_copies.py` also needs scipy. `check_numbers.py` recomputes every number quoted in the note. The other five test the proofs of Section 9. `check_composition.py` also rebuilds OpenAI's entangled example in dimension ten and its twenty kernel vectors. `check_entangled.py` and `check_perfect.py` repeat the computations behind Theorem 9.7 and Proposition 9.9 from the definitions; their finite checks are exact. `check_perfect.py` also tests the theorem of Chen and Đoković used in Proposition 9.12 on random states, and computes how rarely copies of a noisy Tiles state lose a test, as in Proposition 9.13, both in floating point. `check_tiles.py` repeats the proof of Proposition 9.15 without Lean, in exact integer interval arithmetic, and encloses $e_0$ in an interval of width $2\cdot10^{-60}$. Each takes less than a minute. In `lake build`, `math/TilesCheck.lean` takes about two minutes, because the kernel runs the interval arithmetic.

## Where the theorems are

All declarations are in the namespace `Theory.BellSigns` unless stated otherwise.

| Note | Declaration | File |
|---|---|---|
| The question N12 | `UnsolvedTargets.manyCopyNonlocality` | [math/ManyCopyTarget.lean](math/ManyCopyTarget.lean#L37) |
| Many-copy nonlocality of one state | `Conclusion` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L19) |
| Filtered realignment, Definition 1.2 | `Gain` | [math/BellCompression.lean](math/BellCompression.lean#L329) |
| Only entangled states are detected | `not_separable_of_gain` | [math/GainEntangled.lean](math/GainEntangled.lean#L126) |
| Theorem A | `manyCopyNonlocality_of_gain` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L61) |
| Theorem B | `ppt_no_uniform_copy_bound` | [math/BellActivation.lean](math/BellActivation.lean#L165) |
| Proposition 3.4 | `Mixture.estimate` | [math/BellRealignment.lean](math/BellRealignment.lean#L85) |
| Theorem 4.2 | `obstruction` | [math/BellRealignment.lean](math/BellRealignment.lean#L285) |
| Corollary 4.3 | `manyCopyNonlocality_of_score` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L65) |
| Proposition 5.1 | `gain_of_distillable` | [math/DistillationGain.lean](math/DistillationGain.lean#L20) |
| Proposition 5.1 | `manyCopyNonlocality_of_distillable` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L77) |
| Proposition 6.1 | `manyCopyNonlocality_ppt_qutrit` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L91) |
| Lemma 7.1 | `small_padded` | [math/BellErasure.lean](math/BellErasure.lean#L272) |
| Theorem 7.4 | `delayed_nonlocality` | [math/BellActivation.lean](math/BellActivation.lean#L145) |
| Proposition 8.2 | `manyCopyNonlocality_iff_full_rank_gain` | [math/DistillationGain.lean](math/DistillationGain.lean#L38) |
| Theorem 9.1 | `Composition.not_gain` | [math/Composition.lean](math/Composition.lean#L402) |
| Theorem 9.1, for maps | `Composition.not_gain_comp` | [math/Composition.lean](math/Composition.lean#L442) |
| Corollary 9.2 | `Composition.undetected_state` | [math/Composition.lean](math/Composition.lean#L544) |
| Corollary 9.2, full rank | `Composition.undetected_full_rank` | [math/Composition.lean](math/Composition.lean#L568) |
| Theorem 9.4 | `TwoCopy.two_copy_gap` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L854) |
| Theorem 9.4, equality | `TwoCopy.two_copy_sharp` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L1370) |
| Corollary 9.5 (1) | `TwoCopy.werner_gainAt_one_iff` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L1326) |
| Corollary 9.5 (2) | `TwoCopy.werner_not_gainAt` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L1279) |
| Corollary 9.5 (2), entangled | `TwoCopy.entangled_without_gain` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L1338) |
| Corollary 9.5 (3) | `TwoCopy.werner_not_distillableAt` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L1332) |
| Lemma 9.6 | `TwoCopy.singlet_bound` | [math/WernerTwoCopies.lean](math/WernerTwoCopies.lean#L393) |
| Theorem 9.7 | `Entangled.entangled_composition` | [math/EntangledComposition.lean](math/EntangledComposition.lean#L135) |
| Theorem 9.7, undetected state | `Entangled.undetected_entangled` | [math/EntangledComposition.lean](math/EntangledComposition.lean#L145) |
| Lemma 9.8 | `Entangled.core` | [math/EntangledCore.lean](math/EntangledCore.lean#L64) |
| Proposition 9.9 (1) | `Perfect.certain_state` | [math/PerfectState.lean](math/PerfectState.lean#L138) |
| Proposition 9.9 (2) | `Perfect.open_set` | [math/PerfectState.lean](math/PerfectState.lean#L150) |
| Lemma 9.10, Huff's criterion | `Perfect.wins_of_kernel` | [math/PerfectKernel.lean](math/PerfectKernel.lean#L326) |
| Lemma 9.11 | `Perfect.exists_points` | [math/PerfectPoints.lean](math/PerfectPoints.lean#L92) |
| Proposition 9.12(1) | `RankBound.conclusion_of_small` | [math/TwoQubits.lean](math/TwoQubits.lean#L781) |
| N12 for two qubits | `RankBound.two_qubits` | [math/TwoQubits.lean](math/TwoQubits.lean#L795) |
| Last step of Proposition 9.12(2) | `Perfect.wins_of_general_position` | [math/LowRank.lean](math/LowRank.lean#L60) |
| Proposition 9.13(1) | `TestGap.passes_power` | [math/TestGap.lean](math/TestGap.lean#L577) |
| Proposition 9.13(2) | `TestGap.manyCopyNonlocality_iff_passes` | [math/TestGap.lean](math/TestGap.lean#L625) |
| Proposition 9.14(1) | `TestGap.passes_size` | [math/TestSize.lean](math/TestSize.lean#L99) |
| Proposition 9.14(2) | `TestGap.manyCopyNonlocality_iff_slow` | [math/TestSize.lean](math/TestSize.lean#L140) |
| Proposition 9.15 | `Theory.Tiles.noisyTiles_threshold` | [math/TilesMain.lean](math/TilesMain.lean#L70) |
| Proposition 9.15 with one copy | `Theory.Tiles.noisyTiles_threshold_one` | [math/TilesOneCopy.lean](math/TilesOneCopy.lean#L85) |
| Proposition 9.15, separable exactly above $e_0$ | `Theory.Tiles.noisyTiles_separable_iff` | [math/TilesMain.lean](math/TilesMain.lean#L118) |
| Proposition 9.15, N12 for the family | `Theory.Tiles.noisyTiles_manyCopy` | [math/TilesMain.lean](math/TilesMain.lean#L129) |
| States near an undetected one | `Composition.open_undetected` | [math/OpenUndetected.lean](math/OpenUndetected.lean#L175) |

In the Lean files, `Perfect.Wins ρ` says that finitely many copies of `ρ` win a finite game with certainty that no classical strategy always wins. `Detected R` means that for some $k$ the sign-probe table of $R^{\otimes k}$ has no local model; it is the conclusion of Theorem 4.2 and implies `Conclusion`, and it is not the hypothesis `Gain`.

These parts of the note are not formalized:
- the trace-norm duality that turns the Lean form of the criterion, a contraction $T$ with $\lvert\langle T,\mathcal R(\sigma)\rangle\rvert>\operatorname{tr}\sigma$, into $\lVert\mathcal R(\sigma)\rVert_1>\operatorname{tr}\sigma$, and likewise the bounds of Section 9, which Lean states for every contraction $T$;
- the published theorems that Proposition 9.12(2), on states of rank four, cites, and with them that part;
- Remark 9.3, and the last paragraphs of Sections 9.3 and 9.4, on where the numbers of the first example come from and on other compositions;
- the equivalence of the Schmidt-rank-two condition `Distillable` with distillability by local operations and classical communication;
- the linear form (2) of the local bound;
- Remark 7.2, that the local model of Lemma 7.1 serves all POVMs at once;
- the closed form of Remark 6.2 and the numbers in Sections 4.4 and 6, which `check_numbers.py` checks;
- in Section 9.7, the value 0.11031 for realignment without filters, which `check_numbers.py` computes, and the enclosure of $e_0$ to 60 digits, which `check_tiles.py` computes.

## Provenance

The ten modules whose names begin with `Bell` come from the public [quantum](https://github.com/Kuprel/quantum) library (formerly physics-lean), which has contained them since [commit `7319001`](https://github.com/Kuprel/quantum/commit/73190019842c2bd20dbf95178143c0609f9fe564). Seven are unchanged copies. `BellDistillation.lean`, `BellLocalTables.lean` and `BellManyCopies.lean` have declarations removed that no result here uses, and `BellManyCopies.lean` imports `math.ManyCopyTarget` in place of the two modules those declarations needed. `DistillationGain.lean`, `Composition.lean`, `OpenUndetected.lean`, `WernerTwoCopies.lean`, `RankBound.lean`, `TwoQubits.lean`, `LowRank.lean`, `TestGap.lean`, `TestSize.lean` and the ten modules whose names begin with `Entangled` or `Perfect` were written for this package, and so were the fourteen modules of Section 9.7: `GainEntangled.lean`, `GramContraction.lean`, `DyadicInterval.lean`, `SlopeArith.lean`, `SlopeFixedPoint.lean`, `KrawCheck.lean` and the eight modules whose names begin with `Tiles`. `math/TilesData.lean` holds the centre of the box and the preconditioner of the kernel check. [explore/gen_lean_cert.py](explore/gen_lean_cert.py) writes it from [output/tiles_certificate.json](output/tiles_certificate.json), which [explore/gen_exact.py](explore/gen_exact.py) computed from numerical solutions found earlier. The kernel checks the data, so these scripts need not be trusted. The other two files copy parts of the same library verbatim:
- `ManyCopyTarget.lean` holds the library's statement of N12, from [lines 36–37, 39–43 and 65–81 of `UnsolvedTargets.lean`](https://github.com/Kuprel/quantum/blob/ff8df458233ffb72dec33da116b09931d6970bda/lean/math/UnsolvedTargets.lean#L36-L81);
- `Separable.lean` holds the definition of separability and the four lemmas about it that the proofs use, from lines [70–97](https://github.com/Kuprel/quantum/blob/ff8df458233ffb72dec33da116b09931d6970bda/lean/math/Locc.lean#L70-L97) and [104–111](https://github.com/Kuprel/quantum/blob/ff8df458233ffb72dec33da116b09931d6970bda/lean/math/Locc.lean#L104-L111) of `Locc.lean`.
