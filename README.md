# How many updates can a softmax reader search?

A notification rule changes from email to text. Both entries are still in the file, separated from the question by many irrelevant edits. Can a model find the last valid rule if it can see the file only through noisy weighted averages?

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Rebuild the PDF](BUILD.md) · [Lean coverage](PROOFS.md) · [Checksums](SHA256SUMS)

Earlier work already provides repeated associative recall, recency mechanisms and hard latest-match lookup. Here we bound the history length a reader can handle **with the same total number of head calls**, bounded score span and a fixed absolute error at every return. Version 1.0.1 presents the complete article in the JMLR preprint style with searchable mathematics and linked references. The results, experimental records and Lean proofs are unchanged. The [original edition](https://github.com/Myles-Li/robust-latest-read/releases/tag/v1.0.0) and [plain text](paper.txt) remain available.

| Reader | Robust length at 2H calls | Sufficient output width per head |
|---|---|---|
| Parallel, including randomized | Θ(H) | 1 |
| Two batches, deterministic | Θ(H²) | 1 |
| Two batches, randomized | Θ(H² log H) | O(log log H) |

The table assumes local immutable records, no extra access, score span log(256n), values in [−1,1] and fixed 0 < ε ≤ 1/8. Randomized success is per fixed input with probability at least 2/3 against **all seed-aware errors**. The double logarithm is an asymptotic refinement with large constants. The simpler suffix construction takes O(log H) coordinates. At width one the randomized lower bound is Ω(H² log H / log log H). Tightness at that width remains open here.

**A constraint that changes the result.** Fixed r-dimensional dot-product keys give Θ(H (log H)^((r−1)/2)) at fixed r for the binary task. The growing-dimension constructions assume explicit local features and routing. The paper does not give a general Transformer lower bound.

**A counterexample worth keeping.** At length 1,024 the original parallel stress test scored 352/1,024. A signed cyclic code solves every input with the same 32 heads, 11 coordinates and error radius 1/32. Two trained eight-call readers also reversed their ordering when the training mix changed. In text-based logs, hard two-round selection exactly reproduced the last predicted match, including its mistakes.

## Reproduce

For the quick checks, install NumPy and run `python -B verify.py`. For the PDF alone, follow [BUILD.md](BUILD.md). The PDF option below requires Tectonic on PATH and retrieves the pinned official style if absent.

For the full set of experiments, use CPython 3.13 in a fresh environment. The recorded versions are in [requirements.txt](requirements.txt). A CPU build of PyTorch 2.8.0 is sufficient. Run in this directory. Use a separate writable cache directory for data.

```sh
python -m pip install -r requirements.txt
python -B verify.py
python -B verify.py --pdf
python -B verify.py --train --text ../latest-read-data
```

The first command after installation needs only NumPy and Python. It verifies every listed SHA-256 digest, runs the rational checks, independent direct normalization, numerical probes and stress-test sweep, and reads the experiment logs. The PDF option rebuilds and checks the article in a temporary directory and reports whether the bytes match. The training option reruns three training programs on CPU and compares all non-timing results. The text option fetches two public datasets, checks their pinned hashes and runs both text tests. Files already in the cache are checked before use. Numerical results can depend on numerical libraries and hardware. Treat a mismatch as a reason to compare the raw logs. Timings and PDF bytes can vary.

### Lean

Use an existing Lake project with built mathlib v4.33.1. One setup on a machine with elan, Git and Python is shown below. The checkout should be separate from this directory.

```sh
git clone --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get)
python -B verify_lean.py ../mathlib4 --replay
```

The verifier uses a fresh temporary output directory, resolves Lean from the given project, compiles the 15 source modules and replays the new declarations with the bundled kernel tool. The checkout and dependency installation are unnecessary if your project already provides the pinned mathlib. See [the actual log](lean.log) and [the proof inventory](PROOFS.md). The full probability and geometry arguments are partly on paper.

### What to run separately

| Files | Purpose |
|---|---|
| [check.py](check.py), [audit.py](audit.py) | Rational margins, pivot enumeration, nested buckets, scalar and rank-two probes. The second program reconstructs dense normalized sums independently. |
| [controls.py](controls.py), [controls.log](controls.log) | Original directed noise sweep and a half-precision overflow example. |
| [narrow.py](narrow.py), [narrow.log](narrow.log) | Log-space simulation of the ideal level race only. The tail failure in one trial is allowed by the probability bound. |
| [learn.py](learn.py), [learn.jsonl](learn.jsonl), [summary.py](summary.py) | Shared learned matcher and fixed readers with positional and payload metrics. Run `python summary.py` for totals, and inspect rows for each seed. |
| [network.py](network.py), [network.jsonl](network.jsonl), [dense.jsonl](dense.jsonl) | Paired 10,340-parameter dot-product readers trained on final payloads. Run `python network_summary.py` and `python network_summary.py dense.jsonl`. Counts are parallel, adaptive, feedback removed, clean parallel, clean adaptive. Timing arrays report projections, cached reads, then full forward passes, parallel first in each pair. |
| [text.py](text.py), [transfer.py](transfer.py) | BANKING77 simulated logs, LongMemEval evidence selection, and whole-intent holdout. [Text results](text.log) and [transfer results](transfer.log) retain failing row identifiers. |
| [typeset.py](typeset.py), [build.py](build.py), [check_pdf.py](check_pdf.py) | Obtain the verified upstream style, compile the [English manuscript](paper.tex) and check the PDF. See [build instructions](BUILD.md). |

The tests use fresh generated numerical keys and human utterances in constructed logs. LongMemEval is an evidence probe only. The stick and sieve controls implement score-level rules. They do not reproduce training or the published systems. The NeurIPS 2026 Sieve comparison is limited to the [official listing and abstract](https://neurips.cc/virtual/2026/poster/148318) and material from an [earlier manuscript](https://openreview.net/pdf/7ef6640a658739a2b1e5f0e8f1e61ad6b730446f.pdf). The [final OpenReview record](https://openreview.net/forum?id=yhRk81TgYO) was not fully accessible. This limits the priority assessment.

## Credits and reuse

This work was developed with AI assistance. It includes original implementations of the tests and proofs. See the article for prior work and the discussion of [Xie et al.](https://arxiv.org/abs/2612.12433), [Tan et al.](https://arxiv.org/abs/2410.17980) and [Brösamle](https://arxiv.org/abs/2609.25802). There has been no external peer review.

- Original project Python and Lean source files and runnable command snippets are covered by [MIT](LICENSE). The AI4Math manuscript helpers `build.py` and `check_pdf.py` and the blank starter carry a separate [MIT notice](STYLE-LICENSE). Retain the copyright and permission notice.
- Original article text (including the content of the LaTeX and plain-text sources), tables, PDF content, documentation and the original presentation of results are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Credit *How Many Updates Can a Softmax Reader Search?*, Latest-Read contributors, [version 1.0.1](https://github.com/Myles-Li/robust-latest-read/tree/v1.0.1). Link to the source you used and the license, preserve notices, and indicate changes.
- The official JMLR style is fetched separately from the [pinned source](BUILD.md) and retains its upstream notices. The embedded font subsets retain their own copyrights and terms, including [Latin Modern](https://ctan.org/pkg/lm) (GUST Font License) and [AMS fonts](https://ctan.org/pkg/amsfonts) (SIL Open Font License). The [DejaVu notices](FONT-LICENSE) apply to the historical 1.0.0 PDF.
- Software dependencies, compiler messages, bibliographic material, source datasets and third-party results remain under their respective terms. Numerical facts are included for verification. No third-party dataset, model weights, papers, software libraries, or copied proof libraries are distributed here. See the original [BANKING77](https://huggingface.co/datasets/PolyAI/banking77) and [LongMemEval](https://huggingface.co/datasets/xiaowu0162/longmemeval-cleaned) data pages before using their content. The code pins data revisions 1846984189f2bc0ac51c6fc3a600fa9e1714e0c6 and 98d7416c24c778c2fee6e6f3006e7a073259d48f, respectively.
