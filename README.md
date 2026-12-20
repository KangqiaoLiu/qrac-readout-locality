# Readout locality and storage thresholds for the square-root bound in quantum random access codes

Kangqiao Liu. Preprint: [arXiv:2607.15617](https://arxiv.org/abs/2607.15617).

This repository contains the numerical data, reproducibility scripts, figure sources, and Lean 4 proofs for the revised article.

- [Numerical verification and figure reproduction](reproduction/README.md)
- [Formal verification and instructions](formalization/README.md)

The numerical verification requires Python 3.9 or later and no third-party Python packages. The four figures are generated from standalone TikZ/PGFPlots sources. The Lean proofs use Lean 4.35.0 with the pinned Mathlib revision in `formalization/lakefile.toml`.

From the repository root, run:

```sh
python3 reproduction/rac.py
python3 reproduction/verify_two_probes.py
```

For the full formal verification, follow the instructions in the formalization README. The general quantum Pauli-weight-one theorem is not claimed as formally verified.

## License

The author's original code, formal proofs, and reproducibility materials are available under [MITNC-1.0](LICENSE). Manuscript text, published articles, third-party material, and dependencies retain their respective rights and licenses. Previously granted rights remain unaffected.
