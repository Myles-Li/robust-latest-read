# Rebuild the preprint

The source of the 18-page article is [paper.tex](paper.tex). This independent manuscript uses the official [JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) in preprint mode. The style implies no submission, acceptance or endorsement.

## Build and inspect

Use Tectonic 0.17.0 on PATH and Python 3.11 or newer. Run in the source directory. To preserve a downloaded PDF for comparison, work in a separate copy or add `--output rebuilt.pdf` to the build command and pass `rebuilt.pdf` to the checker.

```sh
python -m pip install -r requirements-paper.txt
python -B typeset.py --style-only
python -B build.py
python -B check_pdf.py
```

The first command installs the PDF inspection dependencies. The second retrieves the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) if missing and verifies its SHA-256, `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The file is excluded from the distribution. You can also save the linked file next to the source with its original LF line endings. Keep its upstream notices intact.

Tectonic fetches missing TeX resources on first use. For an offline build with the style present and the TeX cache populated, run `python -B build.py --cached`. The historical command `python -B typeset.py` now obtains the style and runs the LaTeX build. The [plain text](paper.txt) remains the original version 1.0.0 manuscript for comparison. The original [ReportLab build](https://github.com/Myles-Li/robust-latest-read/tree/v1.0.0) is preserved at that tag.

The build script defaults SOURCE_DATE_EPOCH to 1797984000 (23 December 2026 UTC) so that checkout times do not change the PDF timestamp. Other engines, bundles, environments and explicit overrides may produce different bytes. To check the distribution without replacing the published PDF, install NumPy as well and run `python -B verify.py --pdf`. It checks the manifest, runs the numerical tests, rebuilds in a temporary directory, checks the new PDF and reports byte equality. Inspect all warnings and rendered pages. The checker tests common layout problems, fonts and metadata. Mathematical review and the [Lean checks](PROOFS.md) are separate.

## Credits

The build and PDF checks use AI4Math manuscript toolkit 2.0. The [MIT notice](STYLE-LICENSE) covers its helper scripts and blank starter. The local build script adds a fixed default epoch. The official style and fonts retain their own terms. The original article is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [credits and reuse](README.md#credits-and-reuse).
