# N12 · Many-copy Bell nonlocality from the realignment criterion

This package accompanies the note [*Many-copy Bell nonlocality from the realignment criterion*](output/pdf/N12.pdf) ([source](N12.tex)) on [Open Quantum Problems N12](https://openquantumproblems.com/p/N12), which asks whether every entangled state becomes Bell nonlocal on finitely many copies.

- **Theorem A.** If some local filtering of a finite block of copies of $\rho$ gives an operator $\sigma$ with $\lVert\mathcal R(\sigma)\rVert_1>\operatorname{tr}\sigma$ (the realignment, or computable cross norm, criterion), then $\rho$ is many-copy Bell nonlocal. The measurements have two outcomes, and no round is discarded.
- **Theorem B.** For every $N$ there is a positive definite state on $\mathbb C^4\otimes\mathbb C^3$ with positive definite partial transpose that is local in every finite Bell experiment on up to $N$ copies and nonlocal on more: superactivation of Bell nonlocality with a bound entangled state.
- **Proposition 6.1.** The two-qutrit states $\rho_t=(\mathbb 1+t\,\Omega)/(9+21t)$, $t>2$, where $\Omega/21=\sigma_4$ is the $\alpha=4$ member of the bound entangled family of Horodecki, Horodecki and Horodecki, are positive definite and PPT, and they are many-copy Bell nonlocal. Remark 6.2 extends this to $t>(1+\sqrt7)/2$ by a closed form for $\lVert\mathcal R(\rho_t)\rVert_1$ (not formalized).
- **Proposition 8.2.** N12 holds if and only if it holds for entangled states that are positive definite and not covered by Theorem A.

For distillable states Theorem A only reproves the results of Zhang, Wang and Chen ([arXiv:2612.26335v2](https://arxiv.org/abs/2612.26335v2)) and of Barizien, Brunner, Donnadieu and Sekatski ([arXiv:2612.24527v1](https://arxiv.org/abs/2612.24527v1)); with the contraction equal to the identity it is Lemma 3 of the latter. The note's introduction says what is new and what remains open.

## Replay

Install [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects Lean 4.33.0, and `lake-manifest.json` pins Mathlib at tag v4.33.0 (commit `db584cd6`). From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 -B check_numbers.py
```

or `./verify.sh`, which runs the same steps. `Audit.lean` walks every declaration of the package, private ones and generated helpers included. It fails if any of them depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, then prints the axioms of the cited theorems. The expected output is in [output/verification.txt](output/verification.txt). `check_numbers.py` needs Python 3.9 or later with numpy, and it recomputes every number quoted in the note.

## Where the theorems are

All declarations are in the namespace `Theory.BellSigns` unless stated otherwise.

| Note | Declaration | File |
|---|---|---|
| The question N12 | `UnsolvedTargets.manyCopyNonlocality` | [math/ManyCopyTarget.lean](math/ManyCopyTarget.lean#L37) |
| Many-copy nonlocality of one state | `Conclusion` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L20) |
| Filtered realignment, Definition 1.2 | `Gain` | [math/BellCompression.lean](math/BellCompression.lean#L329) |
| Theorem A | `manyCopyNonlocality_of_gain` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L62) |
| Theorem B | `ppt_no_uniform_copy_bound` | [math/BellActivation.lean](math/BellActivation.lean#L165) |
| Proposition 3.4 | `Mixture.estimate` | [math/BellRealignment.lean](math/BellRealignment.lean#L85) |
| Theorem 4.2 | `obstruction` | [math/BellRealignment.lean](math/BellRealignment.lean#L285) |
| Corollary 4.3 | `manyCopyNonlocality_of_score` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L66) |
| Proposition 5.1 | `gain_of_distillable` | [math/DistillationGain.lean](math/DistillationGain.lean#L20) |
| Proposition 5.1 | `manyCopyNonlocality_of_distillable` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L78) |
| Two qubits | `manyCopyNonlocality_two_qubit` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L84) |
| Proposition 6.1 | `manyCopyNonlocality_ppt_qutrit` | [math/BellManyCopies.lean](math/BellManyCopies.lean#L101) |
| Lemma 7.1 | `small_padded` | [math/BellErasure.lean](math/BellErasure.lean#L272) |
| Theorem 7.4 | `delayed_nonlocality` | [math/BellActivation.lean](math/BellActivation.lean#L145) |
| Proposition 8.2 | `manyCopyNonlocality_iff_full_rank_gain` | [math/DistillationGain.lean](math/DistillationGain.lean#L38) |
| Pure states (Gisin) | `Theory.GisinTheorem.manyCopyNonlocality_pure` | [math/GisinTheorem.lean](math/GisinTheorem.lean#L653) |

In the Lean files, `Detected R` means that for some $k$ the sign-probe table of $R^{\otimes k}$ has no local model; it is the conclusion of Theorem 4.2 and implies `Conclusion`, and it is not the hypothesis `Gain`.

These parts of the note are not formalized:
- the trace-norm duality that turns the Lean form of the criterion, a contraction $T$ with $\lvert\langle T,\mathcal R(\sigma)\rangle\rvert>\operatorname{tr}\sigma$, into $\lVert\mathcal R(\sigma)\rVert_1>\operatorname{tr}\sigma$;
- the equivalence of the Schmidt-rank-two condition `Distillable` with distillability by local operations and classical communication;
- the linear form (2) of the local bound;
- Remark 7.2, that the local model of Lemma 7.1 serves all POVMs at once;
- the case of a qubit on Bob's side in Section 5;
- the closed form of Remark 6.2 and the numbers in Sections 4.4 and 6, which `check_numbers.py` checks.

## Provenance

Twenty-four of the 25 modules in `math/` come from the [physics-lean](https://github.com/Kuprel/physics-lean) library; `DistillationGain.lean` was written for this package. `ManyCopyTarget.lean` holds the library's statement of N12, copied verbatim from [lines 36–37, 39–43 and 65–81 of `UnsolvedTargets.lean`](https://github.com/Kuprel/physics-lean/blob/ff8df458233ffb72dec33da116b09931d6970bda/lean/math/UnsolvedTargets.lean#L36-L81). The rest of that file is left out, and so are the modules it imports. In `GisinTheorem.lean` the only change is its first line, which imports `math.ManyCopyTarget` in place of `math.UnsolvedTargets`. All other modules taken from the library are unchanged copies.
