# Domination by positive Riesz operators

This Lean 4 project proves the following theorem for both real and complex Banach lattices.

> Let $S$ and $T$ be bounded operators on a Banach lattice with $0 \le S \le T$.
> If $T$ is a Riesz operator, then $S$ is a Riesz operator.

Here $0 \le S \le T$ means that $S$ and $T-S$ are positive. An operator is Riesz when its essential spectral radius vanishes. The formalization defines this radius using the Calkin algebra and complexifies real operators first.

The vanishing condition matters. The project also constructs a pair of positive operators on a real $L^2$ space for which $S \le T$ and $r_{\mathrm{ess}}(S) > r_{\mathrm{ess}}(T)$. See [Counterexample.lean](DominationRiesz/Counterexample.lean).

## Build and check

With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env leanchecker DominationRiesz
```

The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4) and [BanLat](https://github.com/davidmunozlahoz/banlat). The last command replays the project declarations in Lean's kernel.

## Main declarations

The [root module](DominationRiesz.lean) exports both versions of the theorem. After building, you can inspect their statements and axioms in a Lean file in this project.

```lean
import DominationRiesz

#check DominationRiesz.isRiesz_of_dominated
#check DominationRiesz.isRealRiesz_of_dominated
#print axioms DominationRiesz.isRiesz_of_dominated
#print axioms DominationRiesz.isRealRiesz_of_dominated
```

## Proof guide

| Step | Where to read |
| --- | --- |
| Define domination, complexification, the Calkin algebra and the measure of noncompactness | [Basic](DominationRiesz/Basic.lean) |
| Represent positive bilinear forms by measures and construct finite nets | [Bilinear](DominationRiesz/Bilinear.lean) |
| Turn order-interval estimates into a norm covering for the cube of an operator | [Cube](DominationRiesz/Cube.lean) |
| Relate finite coverings to Fredholm operators and the essential spectral radius | [Fredholm](DominationRiesz/Fredholm.lean) and [Spectral](DominationRiesz/Spectral.lean) |
| Prove discreteness of the nonzero spectrum and construct finite-rank spectral projections | [Approximation](DominationRiesz/Approximation.lean), [DiscreteSpectrum](DominationRiesz/DiscreteSpectrum.lean) and [Contours](DominationRiesz/Contours.lean) |
| Apply the covering estimate to powers and let the spectral cutoff tend to zero | [DominationRiesz](DominationRiesz.lean) |

## License

This project is licensed under the [Apache License, Version 2.0](LICENSE).
