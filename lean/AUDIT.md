# Coverage and dependencies

All four compared declarations are conditional. [PrintAxioms.lean](PrintAxioms.lean) prints their types and kernel dependencies. The expected set is contained in `propext`, `Classical.choice` and `Quot.sound`. There are no additional axiom declarations or computer certificates.

The kernel list does not include the propositions bound as hypotheses. Read [the input definitions](PlaneGap/Definitions.lean) and the [reading guide](WHAT_TO_READ.md) for those. For a fresh check run `./scripts/check.sh` in this directory. It fails on a missing report, an unexpected axiom, a mismatched claim map or an open proof outside the comparison statement file.

Copyright © Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
