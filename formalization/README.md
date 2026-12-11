# Formal verification in Lean 4

The formalization proves the operational classical logarithmic-storage law (Theorem 2), its least-violating-integer-storage limit, and the two-read minimum for classical violations with shared randomness. It does not certify the entire manuscript.

| Source | Main result |
| --- | --- |
| `logarithmic/LogarithmicLimit.lean` | `operational_logarithmic_limit`: exact leading bias under arbitrary private stochastic decoding, with matching deterministic-decoder achievability. |
| `logarithmic/LeastViolationEndpoint.lean` | `least_violating_storage_logarithmic_limit` and `eventually_least_violating_storage_is_witness`: the asymptotic least actual integer budget for a strict violation. |
| `stage1/ProtocolEndpoint.lean` | `two_probe_shared_RAC`: the shared-randomness 36-to-23 graph-cut code with success 1385/1536 and fixed two-read addresses per query and seed. |
| `one_probe/OneProbeMeasure.lean` | `classical_one_probe_arbitrary_seed`: the classical one-read ceiling for arbitrary input-independent shared randomness. |
| `one_probe/SharpProbeBudget.lean` | `two_reads_suffice_one_does_not`: the combined sufficiency and impossibility at the same blocklength and memory budget. |

## Reproduce

Install elan and use the pinned Lean 4.35.0 toolchain. Mathlib is pinned in the Lake configuration. From the repository root:

```sh
cd formalization
lake update
lake exe cache get
lake env bash verify_endpoints.sh
```

Python 3 is required for the logarithmic build script. Pass `finite` or `logarithmic` to verify one group separately. The scripts compile the selected endpoints in fresh temporary directories. The supplied clean-build logs under `validation/` report the axiom dependencies of the final theorems. All endpoint proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization establishes the statements of Theorem 2; parts of its proof use a different argument from the written appendix.
