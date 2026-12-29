# Sources and attribution

Adam Henriksson, [Angular concentration and a sharp weighted threshold for nonnegative potentials](https://doi.org/10.5281/zenodo.25673364). 27 December 2026. Section 2, Lemma 4, equations (4) and (5), p. 5, and the null-carrier argument in Section 7, proof of Theorems 2 and 3, p. 35. Only the abstract steps specified in the alignment are formalized.

Original material and adaptations © 2026 Adam Henriksson. Distributed under [Creative Commons Attribution 4.0 International](LICENSE). Cited works and dependencies retain their respective licences.

The ten modules in Weighted-threshold/verification accompany the cited preprint. Projection.lean contains the diagonal estimate. Carrier.lean contains the measure-theoretic argument for a given family. This project also proves the passage from residual series on a dense family to a common carrier for every vector. OpenAI Codex (GPT-6) adapted the ten Lean files to the module system, moved the axiom reports out of the proof files, wrote the comparison statements, formulated and proved the combined carrier criterion, prepared the project files and documentation, and ran local checks.

The source archive supplied for this version has SHA-256 digest `24c337e4363c4d29e5b9bf58ca99b3da142ef16c55ab1fc1fe874d84b6c7b1d0`. [Source file digests](provenance/inputs.tsv) identify the original Lean files. [Repository digests](provenance/SHA256SUMS) cover the submitted files except the checksum list itself.
