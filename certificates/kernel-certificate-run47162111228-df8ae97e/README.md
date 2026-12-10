# Official CI kernel certificate: run 47162111228 on commit df8ae97e

`kernel-certificate-run47162111228.zip` is the GitHub Actions artifact `kernel-certificate`
(artifact id 15754592984) from the push run of the workflow "Kernel certificate":

- Run: https://github.com/BenFrohman/torus-velocity-tether/actions/runs/47162111228 (conclusion: success)
- Commit: df8ae97e313cdb73c6e3ea4a00cf716875d788c5 (main, "Merge pull request #3 from BenFrohman/ga50-ci-layout")
- Run date: 2026-12-03 11:25 CT (17:25 UTC)
- Artifact expires on GitHub: 2027-03-03
- Zip SHA-256: 0e1ca1723230a2107666aee80d59e4d9c9cd406f29a632d81640189eb051c7fd

The zip is committed byte-for-byte as GitHub produced it (downloaded from the artifact API; its
members were checked against `gh run download` of the same artifact). The Lean sources, lakefile,
lake-manifest.json and lean-toolchain at df8ae97e are identical to those on `main` when this file was added.

Contents (8 files, unmodified; SHA-256 of each in `SHA256SUMS.txt`):
KernelCertificateAudit.lean, axioms.raw.txt, axioms.txt, build.log, environment.txt, leanchecker.txt, modules.txt, sorry-scan.txt.

Result lines, quoted from the files:
- environment.txt: `lean-toolchain: leanprover/lean4:v4.30.0-rc1`
- build.log: `Build completed successfully (8271 jobs).`
- sorry-scan.txt: `RESULT: 0 hits`
- axioms.txt: `AUDIT PASS: 69 theorems in 1 modules depend only on propext, Classical.choice, Quot.sound (or on no axioms)`
- leanchecker.txt: `RESULT: 2 of 2 modules replayed through the kernel, 0 failures`

Why a zip and not the extracted files: the artifact's generated `KernelCertificateAudit.lean`
has no module header and is not a built module, so committing it extracted would put an
unbuilt `.lean` file in the tree. The zip keeps every artifact file exactly as CI produced it.

The older certificate files elsewhere in certificates/ (run 43937836399) are unchanged and kept as history.
