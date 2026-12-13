# Manuscripts

The [full paper](tree-extrema.pdf) includes the proofs, an example with both attaining trees, and the asymptotic results. The [short note](finite-bounds.pdf) gives the two finite arguments separately.

Each article is self-contained. The [main source](tree-extrema.tex) draws its figure with TikZ. Both articles include their bibliographies in the source.

## Rebuilding

Run these commands in this directory with Tectonic. The first run may download standard LaTeX packages and fonts.

```sh
tectonic tree-extrema.tex
tectonic finite-bounds.tex
```

For an online LaTeX editor, import the source of the article you want and select it as the main document.

The supplied PDFs were compiled with Tectonic 0.17.0. A fresh build from the sources produced the same 10 pages for the paper and 3 pages for the note, with no warnings. Different TeX distributions may break lines and pages differently.

See the [formal proof guide](../FINITE-PROOF.md) for the precise scope of the Lean results.
