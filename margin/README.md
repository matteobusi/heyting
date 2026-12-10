# Margin certificate

`heyting.receipt` is a [Margin](https://matteobusi.github.io/margin/) receipt: a STARK proof
(RISC Zero, post-quantum, no trusted setup) that a Lean kernel (nanoda_lib, Margin checker
0.0.6) accepted every theorem in `Heyting/Guarantees.lean`, with every Heyting declaration
they depend on, over Mathlib v4.28.0:

- `Dialect.Pipeline.target_statementVars_nodup`
- `Dialect.Pipeline.generateSourceWitness_eq_ok`
- `Dialect.Pipeline.generateSourceWitness_inputs`
- `Dialect.Pipeline.generated_complete`
- `Dialect.Pipeline.proveEntry_sound`
- `Dialect.Pipeline.proveEntry_complete`
- `Dialect.Pipeline.determines_iff`
- `Dialect.Pipeline.inputs_determine_objects_iff`
- `Dialect.Pipeline.compiler_guarantee`

The receipt reveals the statements and the definitions they use, not the proofs.

| | |
|---|---|
| Checker | Margin 0.0.6, image ID `1f29e4a00c5a76da8a48570da5a5d1767017a8d7551e042aa2596af1fbe7b210` |
| Environment | Mathlib 8f9d9cf (v4.28.0), `env_root` `bb878a116f7787b00ad3b56a9ef2b12062db6f155332454b0081829db34b1af0` |
| Axioms | listed in the receipt (`margin verify`) |

## Check it

In the browser: drop `heyting.receipt` on <https://matteobusi.github.io/margin/#/verify>.

Against this commit's source (what CI does, `.github/workflows/margin.yml`):

```bash
CLAIMS="Dialect.Pipeline.target_statementVars_nodup Dialect.Pipeline.generateSourceWitness_eq_ok Dialect.Pipeline.generateSourceWitness_inputs Dialect.Pipeline.generated_complete Dialect.Pipeline.proveEntry_sound Dialect.Pipeline.proveEntry_complete Dialect.Pipeline.determines_iff Dialect.Pipeline.inputs_determine_objects_iff Dialect.Pipeline.compiler_guarantee"
margin export --project . Heyting statement.ndjson $CLAIMS
margin match margin/heyting.receipt mathlib-8f9d9cf.cache statement.ndjson $CLAIMS
```

`match` fails if a claimed statement, or a definition it depends on, differs from the
receipt. Changing only proofs keeps it valid.

## Re-prove

After changing a statement or a definition it uses (about 8 G cycles; ~2.5 h on one
data-centre GPU):

```bash
margin build --project . mathlib-8f9d9cf.cache Heyting margin/heyting.receipt $CLAIMS
```

Each claimed theorem must sit in a module that no other module imports (`Heyting/Guarantees.lean`).
`WitnessExecution.genWitness_fault`, cited in the guarantee's documentation, is not claimed: its
module is imported by others.
Root-level names must not clash with Mathlib's, even in modules Heyting does not import:
Margin's environment is all of Mathlib (hence `ConstraintLanguage`, not `Language`).
