# Auditing External Lean 4 Repositories

When you evaluate an external Lean 4 repository for unfinished proofs, custom axioms, non-terminating definitions, hidden panics, or unproved compiled-code replacements, you generally want an honest verdict without modifying upstream files or altering the project's toolchain. Regula issues a formally proved verdict only on its single pinned Lean release (v4.37.1) and its published named configurations (see [the reference guide](../SPEC.md#before-you-adopt-it) and [the formal specification](../specification/README.md#the-named-configurations)). Pick the matching native Regula route (preferring the full verdict over a proof verdict when eligible); when a repository sits outside Regula's single-toolchain or Lake contract, never rewrite upstream files or claim a Regula verdict—run a read-only environment inspection script under the target's own Lean toolchain and report its output as an unproved diagnostic audit.

## Route decision matrix

Check the target repository's `lean-toolchain`, Lake configuration (`lakefile.toml` vs. `lakefile.lean`), `[[require]]` dependencies, `defaultTargets`, and whether its files are `module` files before choosing a route:

| Target repository shape | Recommended route | Upstream checkout edited? | Verdict and trust boundary |
| --- | --- | --- | --- |
| Pinned `leanprover/lean4:v4.37.1`, `lakefile.toml` (no `lakefile.lean`), zero `[[require]]`, no Mathlib, `lean_lib` `defaultTargets` with `roots` or single-module `globs`, `module` files inside `RG1010` | **Full verdict:** `REGULA_FULL=DIR lake exe lint [PROFILE]` from a Regula checkout built apart from `DIR` | No (reads `DIR` and builds only in an isolated temporary directory) | **Regula full verdict** (`RG1010` + `RG1001`–`RG1006`, `RG1011`–`RG1013`, `RG3010`, `RG2001`). Holds under H1–H5 and [the trusted base](../specification/README.md#the-trusted-base), even if the project is aimed at the checker or toolchain ([`SPEC.md#full-verdict`](../SPEC.md#full-verdict)). |
| Pinned `leanprover/lean4:v4.37.1`, `lakefile.toml` (no `lakefile.lean`), zero `[[require]]` (no shared-`leanLibDir` path dependency), non-empty `lean_lib` `defaultTargets`, outside `RG1010` (for example, macros, syntax, deriving, directory `globs` such as `Pkg.+`, or non-`module` files) | **Out-of-tree proof verdict:** `lake build --wfail` in `DIR`, then `REGULA_PROOF=DIR lake exe lint [PROFILE]` from a Regula checkout built apart from `DIR` | No edits to `lakefile.toml` or `lake-manifest.json` (`lake build --wfail` writes only `.lake/` build artifacts; use a disposable clone if the checkout must stay completely untouched) | **Regula proof verdict** (`RG1001`–`RG1006`, `RG1011`–`RG1013`, `RG3010`, `RG2001`; no `RG1010`). Non-`module` claimed files fail `RG1013` (exit `1`) while still receiving kernel replay and `RG1001`–`RG1006`/`RG1011`–`RG1012` diagnostics. Does not rebuild `DIR` or detect stale edits. Holds only for a project placing no file or code aimed at the checker or toolchain ([`SPEC.md#proof-verdict`](../SPEC.md#proof-verdict)). |
| Pinned `leanprover/lean4:v4.37.1` with `[[require]]` dependencies (such as Mathlib) or default `lean_exe` targets (`lakefile.toml`) | **Disposable-clone in-tree proof verdict:** clone to a temporary directory, wire Regula in the disposable clone's `lakefile.toml`, and run `lake update regula && lake build --wfail && lake lint` | No (only the disposable clone is modified; discard it afterward) | **Regula proof verdict** (`RG1001`–`RG1006`, `RG1011`–`RG1013`, `RG3010`, `RG2001`; no `RG1010`). A `pass` requires every claimed module (and dependencies imported by `module` files) to be a `module` file (`RG1013`); non-`module` builds still receive kernel replay and `RG1001`–`RG1006`/`RG1011`–`RG1012` diagnostics alongside `RG1013` findings (`fail`, exit `1`). Runs project and dependency build-time code; holds only for a project placing no file or code aimed at the checker or toolchain ([`SPEC.md#proof-verdict`](../SPEC.md#proof-verdict)). |
| Different `lean-toolchain` (not `v4.37.1`), `lakefile.lean` you must not edit, or a non-Lake build layout | **Read-only fallback:** run an external Lean `Environment` audit script via the target's own `lake env lean --run` (or `LEAN_PATH=... lean --run`) | No (keep the audit script outside the target repository) | **No Regula verdict.** Carries zero Regula proved-verdict standing, performs no empty-kernel replay, and runs inside the target's own build environment ([honest fallback below](#honest-fallback-outside-regulas-contract)). |

- **Named configurations stay strict:** Every Regula verdict above holds only for the published named configurations in [`SPEC.md#before-you-adopt-it`](../SPEC.md#before-you-adopt-it) and [`specification/README.md#the-named-configurations`](../specification/README.md#the-named-configurations) (`leanprover/lean4:v4.37.1`, macOS 27.2 on Apple silicon or Ubuntu 24.04.5 LTS on x86-64, no Lake options such as `lake -d` or `lake -f`, and only the route's own environment variables set). Combining `REGULA_FULL` with `REGULA_PROOF`, `REGULA_SHARD`, or `REGULA_RECEIPT_OUT` fails closed as `incomplete (RG2001)` (exit `2`).
- **Older Lean toolchains:** Check [the release history](https://github.com/rbeauchamp/regula/releases) to see whether an archived Regula release pinned the target's exact Lean release; archived releases stay bound to their own release tag and specification rather than `<latest-release-tag>`. If no release matches, use the read-only fallback below.
- **Large dependency cones:** On either `v4.37.1` proof route, you can distribute kernel cone replay across `K` workers via `REGULA_SHARD=s/K REGULA_RECEIPT_OUT=PATH` and `lake exe verify_shards` under `Assumption.shardTransport` ([`SPEC.md#sharded-proof-verdict-regula_shard-and-verify_shards`](../SPEC.md#sharded-proof-verdict-regula_shard-and-verify_shards)).
- **Prebuilt binaries vs. source checkout:** Verified release archives (`SHA256SUMS.txt` + SLSA provenance in [`SPEC.md#prebuilt-release-binaries-sha-256--slsa-provenance`](../SPEC.md#prebuilt-release-binaries-sha-256--slsa-provenance)) avoid compiling Regula for standalone `REGULA_FULL`, `REGULA_PROOF`, and `verify_shards` checks, while the formally audited named configurations remain the published `lake lint`, `lake exe lint`, and `lake exe verify_shards` invocations.

## Native Regula routes on Lean `v4.37.1`

Use the current tag from [GitHub Releases](https://github.com/rbeauchamp/regula/releases/latest) in place of `<latest-release-tag>` (or test directly from an unreleased Regula checkout when evaluating unreleased changes; omitting `[PROFILE]` / `lintDriverArgs` defaults to `standard-logical`).

### 1. Standalone closed-language libraries (`REGULA_FULL=DIR`)

Build Regula once outside the target repository, then invoke `REGULA_FULL` with `REGULA_PROOF`, `REGULA_SHARD`, and `REGULA_RECEIPT_OUT` unset:

```sh
git clone --branch <latest-release-tag> https://github.com/rbeauchamp/regula /path/to/regula &&
  (cd /path/to/regula && lake build lint) &&
  (cd /path/to/regula && env -u REGULA_PROOF -u REGULA_SHARD -u REGULA_RECEIPT_OUT REGULA_FULL=/path/to/target lake exe lint)
```

Exit `0` gives a full verdict on the exact real path printed at the end of the final line. Exit `1` means either `RG1010` refused the source/config before compiling anything or a post-build rule failed; exit `2` means `incomplete (RG2001)`; exit `3` means `require` or Mathlib leaves only a proof verdict (building nothing). Full requirements and limits are in [`SPEC.md#the-full-gate`](../SPEC.md#the-full-gate).

### 2. Zero-dependency `lakefile.toml` packages outside `RG1010` (`REGULA_PROOF=DIR`)

When a zero-dependency `lakefile.toml` library uses macros, custom syntax, deriving handlers, directory globs (`Pkg.+`), or non-`module` files refused by `RG1010`—and has no `lakefile.lean`—build it first with `--wfail`, then run `REGULA_PROOF` from your separate Regula checkout with `REGULA_FULL`, `REGULA_SHARD`, and `REGULA_RECEIPT_OUT` unset:

```sh
(cd /path/to/target && lake build --wfail) &&
  (cd /path/to/regula && env -u REGULA_FULL -u REGULA_SHARD -u REGULA_RECEIPT_OUT REGULA_PROOF=/path/to/target lake exe lint)
```

This never creates or modifies `/path/to/target/lakefile.toml` or `/path/to/target/lake-manifest.json`. Because `lake build --wfail` runs project build-time code beforehand, this proof verdict holds only when the target places no file or code aimed at the checker or toolchain, and does not detect edits made after the build ([`SPEC.md#out-of-tree-proof-verdict-regula_proofdir`](../SPEC.md#out-of-tree-proof-verdict-regula_proofdir)).

### 3. Projects with dependencies or Mathlib (disposable-clone `lake lint`)

Because `REGULA_FULL` refuses `[[require]]` (exit `3`) and `REGULA_PROOF` loads only the root package's own `leanLibDir` (failing closed as `incomplete (RG2001)` when imported dependencies live in separate package build directories), audit a `v4.37.1` repository with dependencies in a disposable clone so the upstream checkout stays untouched:

1. Clone the target repository at the exact commit under audit into a fresh temporary directory `/path/to/disposable-clone`.
2. In `/path/to/disposable-clone/lakefile.toml` (only in the disposable clone), set `lintDriver = "regula/lint"` (and optionally `lintDriverArgs = ["choice-free"]` or `["kernel-only"]`; omitting it defaults to `standard-logical`) and add a `[[require]]` entry pinning `https://github.com/rbeauchamp/regula` at `rev = "<latest-release-tag>"` ([`SPEC.md#in-tree-proof-verdict-lake-lint`](../SPEC.md#in-tree-proof-verdict-lake-lint)).
3. Run the three commands in order from `/path/to/disposable-clone` with no Lake options and all four `REGULA_*` variables unset, then remove `/path/to/disposable-clone`:

```sh
(cd /path/to/disposable-clone &&
  env -u REGULA_FULL -u REGULA_PROOF -u REGULA_SHARD -u REGULA_RECEIPT_OUT \
    sh -c 'lake update regula && lake build --wfail && lake lint')
```

Note two boundaries of this route: (a) `RG1013` requires every claimed module—and Lean requires every dependency module imported by a `module` file—to be a `module` file to obtain a `pass` (a non-`module` `v4.37.1` build still receives kernel replay and `RG1001`–`RG1006`/`RG1011`–`RG1012` diagnostics alongside `RG1013` findings, exiting `1`); and (b) `lake build --wfail` and in-tree `lake lint` run inside the target's Lake environment, so this verdict holds only for a repository placing no file or code aimed at the checker or toolchain ([`SPEC.md#proof-verdict`](../SPEC.md#proof-verdict)). Repositories configured with `lakefile.lean` are refused by both `REGULA_FULL` (exit `1`) and `REGULA_PROOF` (exit `2`); although editing a disposable `lakefile.lean` can invoke in-tree `lake lint` on `v4.37.1` (while trusting `lakefile.lean` not to subvert Lake), prefer the read-only fallback below whenever modifying `lakefile.lean` is undesirable.

## Honest fallback outside Regula's contract

Under [the 2026-11-01 simplicity constraint](../specification/confirmation.md#2026-11-01) (*"one toolchain, one way to run it, a closed input, and a truthful refusal for anything else"*), Regula deliberately refuses external repositories that pin a different Lean release, rely on `lakefile.lean` without in-tree integration, or use a non-Lake build layout.

When auditing such a repository:

- **Never mutate upstream toolchains or fake a Regula verdict.** Do not edit `lean-toolchain` to `v4.37.1`, do not strip dependencies or macros to force `REGULA_FULL` to run, and do not report a fallback script's output as a Regula pass.
- **State its exact standing upfront.** A read-only script running inside the target's own toolchain carries **zero Regula proved-verdict standing**: it has no `rgXXXX_exact` proof, performs no independent empty-kernel replay (`RG2001`), provides no build-time isolation (`RG1010`), and trusts the target's build, `.olean` files, and Lean environment. Report its output strictly as an unproved ad-hoc `Environment` inspection on the target's own Lean release.

### Read-only Lean `Environment` audit script

Place a standalone script outside the target repository (for example, `/path/to/audit_env.lean`), build the target with its own toolchain (`lake build` inside the target repository, or the target's native build command for a non-Lake project), and run the script read-only against the target's compiled modules:

```lean
import Lean
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.InitAttr
import Lean.ExtraModUses

open Lean

private def directUses (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants.push `Eq
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.type.getUsedConstants ++ v.all.toArray
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray ++ v.all.toArray

private def collectTransAxioms (env : Environment) (root : Name) (rootCI : ConstantInfo) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack : List (Name × ConstantInfo) := [(root, rootCI)]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (n, ci) :: rest =>
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      if ci.isAxiom then
        axioms := axioms.insert n
      for u in directUses ci do
        if !visited.contains u then
          if let some uci := env.find? u then
            stack := (u, uci) :: stack
  return axioms

private def transImportedMods (env : Environment) (rootIsModule : Bool)
    (directImps : List Import) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut seenAll : NameSet := {}
  let mut stack : List (Name × Bool) :=
    directImps.map fun imp => (imp.module, !rootIsModule || imp.importAll)
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (m, all) :: rest =>
      stack := rest
      if all then
        if seenAll.contains m then continue
        seenAll := seenAll.insert m
        seen := seen.insert m
      else
        if seen.contains m then continue
        seen := seen.insert m
      if let some idx := env.getModuleIdx? m then
        if let some md := env.header.moduleData[idx.toNat]? then
          let followPriv := all || !md.isModule
          for imp in md.imports do
            if imp.isExported || followPriv then
              let nextAll := !rootIsModule || (all && imp.importAll)
              let visited := if nextAll then seenAll.contains imp.module else seen.contains imp.module
              if !visited then
                stack := (imp.module, nextAll) :: stack
  return seen

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "usage: lake env lean --run /path/to/audit_env.lean <Module> ..."
  initSearchPath (← findSysroot)
  let roots := args.toArray.map fun s => ({ module := s.toName } : Import)
  let env ← importModules roots {} (loadExts := false) (level := .private)
  let mut indirectByDecl : Std.HashMap Name (Array Name) := {}
  let mut revPreserve : NameSet := {}
  for i in [:env.header.moduleData.size] do
    if let some modName := env.header.moduleNames[i]? then
      for e in Lean.getIndirectModUses env i do
        indirectByDecl := indirectByDecl.alter e.declName fun prev =>
          some ((prev.getD #[]).push modName)
      if Lean.isExtraRevModUse env i then
        revPreserve := revPreserve.insert modName
  let mut totalMods : Nat := 0
  let mut totalConsts : Nat := 0
  for root in roots do
    let some idx := env.getModuleIdx? root.module
      | throw <| IO.userError s!"module not found: {root.module}"
    let some modData := env.header.moduleData[idx.toNat]?
      | throw <| IO.userError s!"missing moduleData for {root.module}"
    let directImps := modData.imports.toList
    let allTrans := transImportedMods env modData.isModule directImps
    let decls := modData.constNames.zip modData.constants
    totalMods := totalMods + 1
    totalConsts := totalConsts + decls.size
    IO.println s!"[audited] {root.module}: {decls.size} constants"
    let mut neededMods : NameSet := {}
    for u in Lean.getExtraModUses env idx.toNat do
      if allTrans.contains u.module then
        neededMods := neededMods.insert u.module
    for m in revPreserve do
      if allTrans.contains m then
        neededMods := neededMods.insert m
    for (n, ci) in decls do
      if ci.isAxiom then
        IO.println s!"[axiom] {root.module}: {n}"
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"[unsafe/partial] {root.module}: {n}"
      if let some impl := Compiler.getImplementedBy? env n then
        IO.println s!"[implemented_by] {root.module}: {n} -> {impl}"
      if isExtern env n then
        IO.println s!"[extern] {root.module}: {n}"
      if let some initFn := getInitFnNameFor? env n then
        IO.println s!"[init] {root.module}: {n} -> {initFn}"
      let axs := collectTransAxioms env n ci
      if axs.contains ``sorryAx then
        IO.println s!"[sorryAx] {root.module}: {n}"
      let nonStd := axs.toList.filter fun a =>
        a != ``sorryAx && a != ``propext && a != ``Quot.sound && a != ``Classical.choice
      if !nonStd.isEmpty then
        IO.println s!"[non-standard-axioms] {root.module}: {n} -> {nonStd}"
      for u in directUses ci do
        if let some ui := env.constants.map₁.findConstModIdxCached? u then
          if let some um := env.header.moduleNames[ui]? then
            if um != root.module && allTrans.contains um then
              neededMods := neededMods.insert um
        for indMod in indirectByDecl.getD u #[] do
          if allTrans.contains indMod then
            neededMods := neededMods.insert indMod
    for i in [:modData.imports.size] do
      if let some imp := modData.imports[i]? then
        if imp.module != `Init && !imp.importAll then
          let coveredWithout := transImportedMods env modData.isModule (directImps.eraseIdx i)
          if neededMods.toList.all (coveredWithout.contains ·) then
            IO.println s!"[unused-direct-import-candidate] {root.module}: {imp.module}"
  IO.println s!"[audited-total] {totalMods} modules, {totalConsts} constants"
```

Run it inside a Lake project without editing any tracked file, passing **every target module that defines declarations** on the command line—the script inspects only the exact modules you name and does not recursively audit imported submodules (on newer Lake releases you can enumerate a library's modules with `lake query`, or list the target's `.lean` module names directly; passing only a library barrel root checks `0` submodule declarations):

```sh
(cd /path/to/target && lake build && lake env lean --run /path/to/audit_env.lean Target.Core Target.Proofs)
```

For a non-Lake layout (such as a Makefile or standalone `lean` build), invoke the target's own `lean` binary with `LEAN_PATH` pointing to its compiled `.olean` output directories, again listing every target module that contains declarations:

```sh
LEAN_PATH=/path/to/target/build/lib lean --run /path/to/audit_env.lean Target.Core Target.Proofs
```

### Reading and triaging fallback output honestly

- **Coverage and barrel roots:** Each run prints `[audited] <Module>: <N> constants` for every module passed on the command line and ends with `[audited-total] <M> modules, <N> constants`. Because the script inspects only the modules you name—not their imported submodules—passing only a library barrel root (a file that re-exports submodules and defines no declarations of its own) reports `0 constants` for that root, skips every submodule's declarations, and lists all of the barrel's re-exported submodules as `[unused-direct-import-candidate]` because the barrel has no local constant uses. Always check `[audited]` and `[audited-total]` to confirm that every target module holding declarations was actually audited.
- **Transitive axioms and `sorryAx`:** `[axiom]`, `[sorryAx]`, and `[non-standard-axioms]` flag declared axioms, proof holes, custom axioms, and native-proof axioms (`._native.*`) reachable from each audited module's own constants (`modData.constants`). If you need a stricter profile (`choice-free` or `kernel-only`), remove `Classical.choice` (and `propext`/`Quot.sound`) from the filter (noting that starting at Lean `v4.37.1`, `termination_by` / `WellFounded.fix` introduces `Classical.choice`).
- **`unsafe` / `partial` and replacement attributes:** `[unsafe/partial]`, `[implemented_by]`, `[extern]`, and `[init]` surface raw environment metadata without Regula's proved exemptions. On modern Lean 4 toolchains, expect compiler-generated `T.ctorIdx` / `T.ctorIdx._impl` pairs and safe recursive `b._unsafe_rec` helpers to appear here—verify each entry against the target source rather than filtering blindly. Note that `getInitFnNameFor?` reports initialization functions on both `def` and `opaque` (`initialize`) declarations and does not report bare `@[init]`/`@[builtin_init]` hooks or `@[csimp]` entries (check `Lean.Compiler.CSimp.ext.ext.getModuleEntries` separately if `@[csimp]` matters).
- **Unused direct imports (`ExtraModUses`):** `[unused-direct-import-candidate]` compares each direct import (excluded by list index rather than module name) against direct constant references plus Lean's `ExtraModUses` metadata (`getExtraModUses`, `getIndirectModUses`, `isExtraRevModUse`), using visibility-aware reachability (`transImportedMods` traverses only `isExported` imports through transitive `module` files unless reached via `importAll` or from a non-`module` root). It is strictly a diagnostic candidate—not a proved unused-import verdict—with three intentional simplifications: (a) it merges `public`, `private`, and `meta` dependency needs into one `NameSet`, so a `public` or non-`meta` direct import can still appear as a candidate when a `private` or `meta` sibling import reaches the same module (including distinct-mode imports of the same module); (b) it tests each direct import independently rather than greedily, so two sibling imports supplying one shared needed module are both flagged even though removing both would break the build; and (c) barrel re-export roots flag every re-exported submodule because they declare no local uses. Verify every candidate by removing it in a scratch copy and rebuilding.
- **Older Lean toolchains:** On Lean 4 releases prior to `v4.37.1` (before `#14362` introduced `ImportedConsts.findConstModIdxCached?`), replace `env.constants.map₁.findConstModIdxCached? u` and `env.header.moduleNames[ui]?` in the `directUses` loop with `env.getModuleIdxFor? u` and `env.header.moduleNames[ui.toNat]?`. On older releases also predating `Lean.ExtraModUses` or the `module` system (`OLeanLevel.private`, `ModuleData.isModule`, `Import.isExported`, `Import.importAll`), omit `import Lean.ExtraModUses`, the `ExtraModUses` state and loops (`indirectByDecl`, `revPreserve`, `getExtraModUses`, `getIndirectModUses`, `isExtraRevModUse`), `(level := .private)` in `importModules`, and the module-system guards (`isModule`, `isExported`, `importAll`) in `transImportedMods` and the candidate loop (treating all transitive imports as visible; note that without `ExtraModUses`, macro/tactic/instance-only imports can appear as unused candidates).
- **What remains unverified:** This script does not replay proofs in an empty kernel, does not inspect build-time code (`run_cmd`, `lakefile.lean`, tactics), does not inspect imperative loops (`while`/`repeat`), `partial_fixpoint`, or forged `._unsafe_rec` names (`RG1006`), hidden panics (`RG1012`), or `module` headers (`RG1013`), does not run Regula's proved `RG3010` visibility-split/greedy check or `.regula-allow.json` allowlist/stale-entry validation (printing only the unproved `[unused-direct-import-candidate]` heuristic above), and does not verify that theorem statements match the author's prose claims. Always read every headline theorem statement by hand and clearly label the audit as an unproved `Environment` inspection, never a Regula verdict.
