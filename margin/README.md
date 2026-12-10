# Margin certificate

`heyting.receipt` is a [Margin](https://matteobusi.github.io/margin/) receipt: a STARK proof
(RISC Zero, post-quantum, no trusted setup) that a Lean kernel (nanoda_lib, Margin checker
0.0.5) accepted these theorems, with every Heyting declaration they depend on, over
Mathlib v4.28.0:

- `Dialect.Pipeline.compiler_guarantee`
- `Dialect.Pipeline.proveEntry_sound`
- `Dialect.Pipeline.proveEntry_complete`

The receipt reveals the statements and the definitions they use, not the proofs.

| | |
|---|---|
| Checker | Margin 0.0.5, image ID `630001d3038e47928f61454d8e7cb6b5a066d98b86b4bb8b8b5552ee99340a35` |
| Environment | Mathlib 8f9d9cf (v4.28.0), `env_root` `bb878a116f7787b00ad3b56a9ef2b12062db6f155332454b0081829db34b1af0` |
| Axioms | listed in the receipt (`margin verify`) |

## Check it

In the browser: drop `heyting.receipt` on <https://matteobusi.github.io/margin/#/verify>.

Against this commit's source (what CI does, `.github/workflows/margin.yml`):

```bash
margin export --project . Heyting statement.ndjson \
  Dialect.Pipeline.compiler_guarantee Dialect.Pipeline.proveEntry_sound Dialect.Pipeline.proveEntry_complete
margin match margin/heyting.receipt mathlib-8f9d9cf.cache statement.ndjson \
  Dialect.Pipeline.compiler_guarantee Dialect.Pipeline.proveEntry_sound Dialect.Pipeline.proveEntry_complete
```

`match` fails if a claimed statement, or a definition it depends on, differs from the
receipt. Changing only proofs keeps it valid.

## Re-prove

After changing a statement or a definition it uses (about 8 G cycles; ~2.5 h on one
data-centre GPU):

```bash
margin build --project . Heyting margin/heyting.receipt \
  mathlib-8f9d9cf.cache \
  Dialect.Pipeline.compiler_guarantee Dialect.Pipeline.proveEntry_sound Dialect.Pipeline.proveEntry_complete
```

Each claimed theorem must sit in a module that no other module imports (`Heyting/Guarantees.lean`).
Root-level names must not clash with Mathlib's, even in modules Heyting does not import:
Margin's environment is all of Mathlib (hence `ConstraintLanguage`, not `Language`).
