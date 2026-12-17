module

public import RegulaSpecification.Proofs.Language
import all Init.Data.Array.BinSearch
import all Init.Data.ByteArray.Lex
import all Init.Data.Ord.String
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Lean.Data.Name
import all Regula.Language
import all Regula.LanguageSet
import all Regula.Verdict

@[expose] public section

namespace RegulaSpecification.Owner

open Lean (Name Syntax)
open Regula.Language
open RegulaSpecification.Language

def Holds (r : Reading) (s : Syntax) : Prop :=
  ∃ f ∈ r.files, ∃ t, (t = f.header ∨ t ∈ f.commands) ∧ Occurs s t

theorem unread_kinds_are_open_text :
    ∀ k ∈ leafKinds, k ∈ [`str, `num, `char, `name, `scientific, `fieldIdx, `interpolatedStrLitKind, `hygieneInfo,
      `Lean.Parser.Command.docComment, `Lean.Parser.Command.moduleDoc, `Lean.Parser.Command.eoi] := by
  decide +kernel

def Reached (r : Reading) : Prop :=
  ConfigClosed r ∧ ReadInFull r ∧ ¬ RequiresDependency r ∧ ¬ MathlibReached r ∧ Covered r

def Refuses (r : Reading) : Prop :=
  decision r ≠ .admitted ∧ (Reached r → decision r = .refused)

theorem refuses_of_position {r : Reading} {f : FileRead} {s t : Syntax} (hf : f ∈ r.files)
    (ht : t = f.header ∨ t ∈ f.commands) (ho : Occurs s t) (hs : ¬ PositionAdmitted f.scopedParsers s) : Refuses r := by
  have hne : decision r ≠ .admitted :=
    offender_not_admitted r f hf s t ht ((mem_offenders_iff _ _ _).mpr ⟨ho, hs⟩)
  refine ⟨hne, fun ⟨c, g, k, m, v⟩ => ?_⟩
  obtain ⟨-, -, -, -, -, h5, h6⟩ := (language_meets_iff decision).mp decision_meets
  by_cases o : FilesAdmitted r
  · exact absurd (h6 r c g k m v o) hne
  · exact h5 r c g k m v o

def namedKinds : List Name :=
  [`Lean.runCmd, `Lean.Parser.Command.eval, `Lean.Parser.Command.guardCmd, `Lean.Parser.Tactic.runTac,
    `Lean.byElab, `Lean.Parser.Tactic.nativeDecide, `Lean.Parser.Command.macro, `Lean.Parser.Command.syntax,
    `Lean.Parser.Command.notation, `Lean.Parser.Command.elab, `Lean.Parser.Command.initialize, `Lean.Parser.Attr.macro]

theorem namedKinds_outside : ∀ k ∈ namedKinds, k ∉ kinds ∧ k ∉ leafKinds := by
  decide +kernel

theorem refuses_named_kinds {r : Reading} {i : Lean.SourceInfo} {k : Name} {as : Array Syntax}
    (hk : k ∈ namedKinds) (h : Holds r (.node i k as)) : Refuses r := by
  obtain ⟨f, hf, t, ht, ho⟩ := h
  have hout := namedKinds_outside k hk
  exact refuses_of_position hf ht ho fun hp => hp.1.elim hout.1 hout.2

theorem refuses_decide_native {r : Reading} {i i' : Lean.SourceInfo} {raw : Substring.Raw} {pre : List Syntax.Preresolved}
    {as : Array Syntax} (ha : as[1]? = some (.ident i' raw `native pre))
    (h : Holds r (.node i `Lean.Parser.Tactic.posConfigItem as)) : Refuses r := by
  obtain ⟨f, hf, t, ht, ho⟩ := h
  refine refuses_of_position hf ht ho fun hp => ?_
  obtain ⟨_, c, _, _, hc, hm⟩ := hp.2.2.2.1 rfl
  rw [ha] at hc
  cases Option.some.inj hc
  exact absurd hm (by decide +kernel)

theorem not_closed_refused (r : Reading) (h : ¬ ConfigClosed r) : decision r = .refused :=
  ((language_meets_iff decision).mp decision_meets).1 r h

theorem refuses_lakefile_lean (r : Reading) (h : r.leanConfig = true) : decision r = .refused :=
  not_closed_refused r fun hc => by simp [hc.2.1] at h

def pluginKeys : List Name := [`plugins, `lean_lib.plugins, `lean_exe.plugins]

theorem pluginKeys_outside :
    ∀ k ∈ pluginKeys, k.getRoot ≠ `require ∧ k ∉ configKeys ∧ k ∉ leancArgKeys ∧
      ∀ o ∈ options, k ≠ `leanOptions ++ o := by
  decide +kernel

theorem refuses_plugin_key (r : Reading) {k : Name} (hk : k ∈ pluginKeys) (h : k ∈ r.configKeys) :
    decision r = .refused := by
  obtain ⟨hr, hn, hl, ho⟩ := pluginKeys_outside k hk
  refine not_closed_refused r fun hc => ?_
  rcases hc.2.2.2.1 k h hr with hm | hm | ⟨o, hm, he⟩
  · exact hn hm
  · exact hl hm
  · exact ho o hm he

theorem leancArgs_eq : leancArgs = ["-ffp-contract=off", "-fno-fast-math"] := by rfl

theorem leancArgKeys_eq : leancArgKeys = [`moreLeancArgs, `lean_lib.moreLeancArgs] := by rfl

theorem refuses_moreLeancArgs_any_flag_outside (r : Reading) {k : Name} {args : List String} {flag : String}
    (he : (k, .flags args) ∈ r.leancArgEntries) (hf : flag ∈ args)
    (h1 : flag ≠ "-ffp-contract=off") (h2 : flag ≠ "-fno-fast-math") :
    decision r = .refused := by
  refine not_closed_refused r fun hc => ?_
  have hadm := (hc.2.2.2.2.2 (k, .flags args) he).2 flag hf
  simp only [leancArgs, List.mem_cons, List.not_mem_nil, or_false] at hadm
  exact hadm.elim h1 h2

theorem refuses_moreLeancArgs_any_nonStringArray (r : Reading) {k : Name}
    (he : (k, .nonStringArray) ∈ r.leancArgEntries) :
    decision r = .refused :=
  not_closed_refused r fun hc => (hc.2.2.2.2.2 (k, .nonStringArray) he).2

theorem refuses_leanExe_moreLeancArgs (r : Reading) (h : `lean_exe.moreLeancArgs ∈ r.configKeys) :
    decision r = .refused := by
  refine not_closed_refused r fun hc => ?_
  have hnot : (`lean_exe.moreLeancArgs).getRoot ≠ `require ∧ `lean_exe.moreLeancArgs ∉ configKeys ∧
      `lean_exe.moreLeancArgs ∉ leancArgKeys ∧ ∀ o ∈ options, `lean_exe.moreLeancArgs ≠ `leanOptions ++ o := by
    decide +kernel
  rcases hc.2.2.2.1 `lean_exe.moreLeancArgs h hnot.1 with hm | hm | ⟨o, hm, he⟩
  · exact hnot.2.1 hm
  · exact hnot.2.2.1 hm
  · exact hnot.2.2.2 o hm he

theorem refuses_weakLeancArgs (r : Reading) {k : Name}
    (hk : k ∈ [`weakLeancArgs, `lean_lib.weakLeancArgs, `lean_exe.weakLeancArgs])
    (h : k ∈ r.configKeys) : decision r = .refused := by
  have hnot : ∀ k ∈ [`weakLeancArgs, `lean_lib.weakLeancArgs, `lean_exe.weakLeancArgs],
      k.getRoot ≠ `require ∧ k ∉ configKeys ∧ k ∉ leancArgKeys ∧ ∀ o ∈ options, k ≠ `leanOptions ++ o := by
    decide +kernel
  obtain ⟨hr, hn, hl, ho⟩ := hnot k hk
  refine not_closed_refused r fun hc => ?_
  rcases hc.2.2.2.1 k h hr with hm | hm | ⟨o, hm, he⟩
  · exact hn hm
  · exact hl hm
  · exact ho o hm he

abbrev n (k : Name) (xs : List Syntax) : Syntax := .node .none k ⟨xs⟩

abbrev a (v : String) : Syntax := .atom .none v

abbrev i (m : Name) : Syntax := .ident .none default m []

abbrev e : Syntax := n `null []

abbrev mods (attrs : Syntax) : Syntax :=
  n `Lean.Parser.Command.declModifiers [e, attrs, e, e, e, e, e]

abbrev byExample (tac : Syntax) : Syntax :=
  n `Lean.Parser.Command.declaration [mods e,
    n `Lean.Parser.Command.example [a "example",
      n `Lean.Parser.Command.optDeclSig [e, n `null [n `Lean.Parser.Term.typeSpec [a ":", i `True]]],
      n `Lean.Parser.Command.declValSimple [a ":=",
        n `Lean.Parser.Term.byTactic [a "by",
          n `Lean.Parser.Tactic.tacticSeq [n `Lean.Parser.Tactic.tacticSeq1Indented [n `null [tac]]]],
        n `Lean.Parser.Termination.suffix [e, e], e]]]

abbrev plusItem (item : Name) : Syntax :=
  n `Lean.Parser.Tactic.optConfig [n `null [n `Lean.Parser.Tactic.configItem [n `Lean.Parser.Tactic.posConfigItem [a "+", i item]]]]

def libraryCode : List Syntax :=
  [byExample (n `Lean.Parser.Tactic.simp [a "simp", n `Lean.Parser.Tactic.optConfig [e], e, e, e, e]),
    byExample (n `Lean.Parser.Tactic.omega [a "omega", n `Lean.Parser.Tactic.optConfig [e]]),
    byExample (n `Lean.Parser.Tactic.decide [a "decide", plusItem `kernel]),
    n `Lean.Parser.Command.variable [e, a "variable",
      n `null [n `Lean.Parser.Term.explicitBinder [a "(", n `null [i `n], n `null [a ":", i `Nat], e, a ")"]]],
    n `Lean.Parser.Command.declaration [mods e,
      n `Lean.Parser.Command.inductive [a "inductive", n `Lean.Parser.Command.declId [i `T, e],
        n `Lean.Parser.Command.optDeclSig [e, e], n `null [a "where"],
        n `null [n `Lean.Parser.Command.ctor [e, a "|", mods e, i `a, n `Lean.Parser.Command.optDeclSig [e, e]]], e,
        n `Lean.Parser.Command.optDeriving [n `null [a "deriving", n `null [n `Lean.Parser.Command.derivingClass [e, i `DecidableEq]]]], e]],
    n `Lean.Parser.Command.declaration [
      mods (n `null [n `Lean.Parser.Term.attributes [a "@[",
        n `null [n `Lean.Parser.Term.attrInstance [n `Lean.Parser.Term.attrKind [e], n `Lean.Parser.Attr.simple [i `expose, e]]], a "]"]]),
      n `Lean.Parser.Command.definition [a "def", n `Lean.Parser.Command.declId [i `f, e],
        n `Lean.Parser.Command.optDeclSig [e, n `null [n `Lean.Parser.Term.typeSpec [a ":", i `Nat]]],
        n `Lean.Parser.Command.declValSimple [a ":=", n `num [a "1"], n `Lean.Parser.Termination.suffix [e, e], e], e]]]

def configurationKeys : List Name :=
  [`name, `version, `description, `keywords, `license, `licenseFiles, `srcDir, `defaultTargets, `lintDriver, `lintDriverArgs,
    `leanOptions.warningAsError, `leanOptions.autoImplicit, `leanOptions.relaxedAutoImplicit, `leanOptions.linter.missingDocs,
    `leanOptions.linter.redundantVisibility, `leanOptions.linter.extra.unreachableTactic,
    `leanOptions.linter.extra.unnecessarySeqFocus, `leanOptions.linter.extra.dupNamespace, `leanOptions.linter.omit,
    `lean_lib.name, `lean_lib.roots, `lean_lib.globs, `lean_exe.name, `lean_exe.root, `lean_exe.supportInterpreter]

def readingOf (keys : List Name) (commands : List Syntax) : Reading where
  toolchainFile := some "leanprover/lean4:v4.37.1"
  leanConfig := false
  configKeys := keys
  openPaths := []
  roots := [`Example]
  reached := [`Example]
  files := [{ module := `Example,
              header := n `Lean.Parser.Module.header [n `null [n `Lean.Parser.Module.moduleTk [a "module"]], e, e],
              commands := commands ++ [n `Lean.Parser.Command.eoi [a ""]],
              parsed := true,
              scopedParsers := [] }]
  unread := []

theorem admits_library_code : decision (readingOf [`name] libraryCode) = .admitted := by
  decide +kernel

def exposePublicSection : Syntax :=
  n `Lean.Parser.Command.section
    [n `Lean.Parser.Command.sectionHeader [n `null [a "@[", a "expose", a "]"], n `null [a "public"], e, e],
      a "section", e]

def exposeDerivingInductive : Syntax :=
  n `Lean.Parser.Command.declaration [mods e,
    n `Lean.Parser.Command.inductive [a "inductive", n `Lean.Parser.Command.declId [i `T, e],
      n `Lean.Parser.Command.optDeclSig [e, e], n `null [a "where"],
      n `null [n `Lean.Parser.Command.ctor [e, a "|", mods e, i `a, n `Lean.Parser.Command.optDeclSig [e, e]]], e,
      n `Lean.Parser.Command.optDeriving [n `null [a "deriving",
        n `null [n `Lean.Parser.Command.derivingClass [n `null [a "@[", a "expose", a "]"], i `DecidableEq]]]], e]]

def exposeMetaSection : Syntax :=
  n `Lean.Parser.Command.section
    [n `Lean.Parser.Command.sectionHeader [n `null [a "@[", a "expose", a "]"], e, e, n `null [a "meta"]],
      a "section", e]

def exposeStandaloneDeriving : Syntax :=
  n `Lean.Parser.Command.deriving [a "deriving", e, a "instance",
    n `null [n `Lean.Parser.Command.derivingClass [n `null [a "@[", a "expose", a "]"], i `DecidableEq]],
    a "for", n `null [i `T]]

theorem admits_expose_public_section :
    decision (readingOf [`name] [exposePublicSection]) = .admitted := by
  decide +kernel

theorem admits_expose_deriving_class :
    decision (readingOf [`name] [exposeDerivingInductive]) = .admitted := by
  decide +kernel

theorem refuses_expose_meta_section :
    decision (readingOf [`name] [exposeMetaSection]) = .refused := by
  decide +kernel

theorem refuses_expose_standalone_deriving :
    decision (readingOf [`name] [exposeStandaloneDeriving]) = .refused := by
  decide +kernel

theorem refuses_derivingClass_outside_classes {r : Reading} {i : Lean.SourceInfo}
    {as : Array Syntax}
    (hbad : ∀ i' raw c pre, as[1]? = some (.ident i' raw c pre) →
      c ∉ [`DecidableEq, `BEq, `Repr, `Inhabited, `Hashable, `Ord, `Nonempty])
    (h : Holds r (.node i `Lean.Parser.Command.derivingClass as)) : Refuses r := by
  obtain ⟨f, hf, t, ht, ho⟩ := h
  refine refuses_of_position hf ht ho fun hp => ?_
  obtain ⟨i', raw, c, pre, h1, hm⟩ := hp.2.2.2.2.1 rfl
  have hsub : ∀ d ∈ derivingClasses,
      d ∈ [`DecidableEq, `BEq, `Repr, `Inhabited, `Hashable, `Ord, `Nonempty] := by
    decide +kernel
  exact hbad i' raw c pre h1 (hsub c hm)

theorem admits_configuration_keys : decision (readingOf configurationKeys []) = .admitted := by
  decide +kernel

theorem refuses_umbrella_linter_options :
    decision (readingOf [`name, `leanOptions.linter.extra] []) = .refused ∧
    decision (readingOf [`name, `leanOptions.linter.all] []) = .refused ∧
    decision (readingOf [`name, `leanOptions.linter.extra.unusedDecidableInType] []) = .refused := by
  decide +kernel

theorem admits_package_moreLeancArgs_both :
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-ffp-contract=off", "-fno-fast-math"])] } = .admitted := by
  decide +kernel

theorem admits_package_moreLeancArgs_subsets :
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags [])] } = .admitted ∧
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-ffp-contract=off"])] } = .admitted ∧
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-fno-fast-math"])] } = .admitted ∧
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-fno-fast-math", "-ffp-contract=off"])] } = .admitted := by
  decide +kernel

theorem admits_leanLib_moreLeancArgs :
    decision { readingOf [`name, `lean_lib.name, `lean_lib.moreLeancArgs] [] with
      leancArgEntries := [(`lean_lib.moreLeancArgs, .flags ["-ffp-contract=off", "-fno-fast-math"])] } = .admitted ∧
    decision { readingOf [`name, `moreLeancArgs, `lean_lib.name, `lean_lib.moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-ffp-contract=off"]),
        (`lean_lib.moreLeancArgs, .flags ["-fno-fast-math"])] } = .admitted := by
  decide +kernel

def disallowedLeancFlags : List String :=
  ["-ffast-math", "-O3", "-O2", "-D", "-DFOO=1", "-include", "-I/tmp", "@args.rsp",
    "-B/tmp", "-Wl,--evil", "-ffp-contract=fast", "-ffp-contract=on", "",
    "-ffp-contract=off -fno-fast-math"]

theorem refuses_disallowed_leancArg_flags :
    ∀ flag ∈ disallowedLeancFlags,
      decision { readingOf [`name, `moreLeancArgs] [] with
        leancArgEntries := [(`moreLeancArgs, .flags [flag])] } = .refused ∧
      decision { readingOf [`name, `moreLeancArgs] [] with
        leancArgEntries := [(`moreLeancArgs, .flags ["-ffp-contract=off", flag])] } = .refused ∧
      decision { readingOf [`name, `lean_lib.moreLeancArgs] [] with
        leancArgEntries := [(`lean_lib.moreLeancArgs, .flags [flag])] } = .refused ∧
      decision { readingOf [`name, `lean_lib.moreLeancArgs] [] with
        leancArgEntries := [(`lean_lib.moreLeancArgs, .flags ["-fno-fast-math", flag])] } = .refused := by
  decide +kernel

theorem refuses_nonStringArray_moreLeancArgs :
    decision { readingOf [`name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .nonStringArray)] } = .refused ∧
    decision { readingOf [`name, `lean_lib.moreLeancArgs] [] with
      leancArgEntries := [(`lean_lib.moreLeancArgs, .nonStringArray)] } = .refused := by
  decide +kernel

theorem refuses_uncovered_moreLeancArgs_key :
    decision (readingOf [`name, `moreLeancArgs] []) = .refused ∧
    decision (readingOf [`name, `lean_lib.moreLeancArgs] []) = .refused := by
  decide +kernel

theorem refuses_require_with_bad_moreLeancArgs :
    decision { readingOf [`name, `require.name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-O3"])] } = .refused := by
  decide +kernel

theorem proofOnly_require_with_good_moreLeancArgs :
    decision { readingOf [`name, `require.name, `moreLeancArgs] [] with
      leancArgEntries := [(`moreLeancArgs, .flags ["-ffp-contract=off", "-fno-fast-math"])] } = .proofOnly := by
  decide +kernel

theorem refuses_run_cmd_in_that_project :
    decision (readingOf [`name] [n `Lean.runCmd [a "run_cmd", n `Lean.Parser.Term.doSeqIndent [n `null []]]]) = .refused := by
  decide +kernel

theorem refuses_decide_native_in_that_project :
    decision (readingOf [`name] [byExample (n `Lean.Parser.Tactic.decide [a "decide", plusItem `native])]) = .refused := by
  decide +kernel

theorem refuses_another_toolchain :
    decision { readingOf [`name] [] with toolchainFile := some "leanprover/lean4:v4.34.0" } = .refused := by
  decide +kernel

open Regula.Closed in
theorem proof_verdict_lines :
    Verdict.proofLine .pass = "regula: proof verdict: pass, which says nothing about what ran during the build" ∧
    Verdict.proofLine .fail = "regula: proof verdict: fail" ∧
    Verdict.proofLine .incomplete = "regula: proof verdict: incomplete (RG2001)" := by
  decide +kernel

open Regula.Closed in
theorem full_gate_lines :
    Report.label (.full .pass) =
      "regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean 4.37.1" ∧
    Report.label (.full .fail) = "regula: full verdict: fail" ∧
    Report.label (.full .incomplete) = "regula: full verdict: incomplete" ∧
    Report.label .proofOnly =
      "regula: only a proof verdict is possible for this project, and nothing was built, so no full verdict: `lake build --wfail` and `lake lint` in the project give it, and they run the project's code and its dependencies'" ∧
    Report.label .refused = "regula: refused before compiling (RG1010), so no build ran and no verdict is given" ∧
    Report.label .incomplete = "regula: incomplete (RG2001): the check could not read the project, so no build ran" := by
  decide +kernel

open Regula.Closed in
theorem verdicts_named :
    (∀ v : Verdict, "regula: proof verdict: ".isPrefixOf (Verdict.proofLine v) = true) ∧
    (∀ v : Verdict, "regula: full verdict: ".isPrefixOf (Report.label (.full v)) = true) ∧
    (∀ r ∈ [Report.proofOnly, .refused, .incomplete],
      "regula: proof verdict: ".isPrefixOf (Report.label r) = false ∧ "regula: full verdict: ".isPrefixOf (Report.label r) = false) := by
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · cases v <;> simp only [String.isPrefixOf, String.startsWith_string_iff, Verdict.proofLine] <;> decide +kernel
  · cases v <;> simp only [String.isPrefixOf, String.startsWith_string_iff, Report.label] <;> decide +kernel
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [String.isPrefixOf, String.startsWith_string_eq_false_iff, Report.label] <;>
      decide +kernel

open Regula.Closed in
theorem pass_lines_name_subject (s : String) :
    Verdict.proofLineOn s .pass =
      "regula: proof verdict: pass, which says nothing about what ran during the build" ++ ", on " ++ detailText s ∧
    Verdict.proofLineOn s .fail = Verdict.proofLine .fail ∧
    Verdict.proofLineOn s .incomplete = Verdict.proofLine .incomplete ∧
    Report.labelOn s (.full .pass) =
      "regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean 4.37.1" ++ ", on " ++ detailText s ∧
    Report.labelOn s (.full .fail) = Report.label (.full .fail) ∧
    Report.labelOn s (.full .incomplete) = Report.label (.full .incomplete) ∧
    Report.labelOn s .proofOnly = Report.label .proofOnly ∧
    Report.labelOn s .refused = Report.label .refused ∧
    Report.labelOn s .incomplete = Report.label .incomplete :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RegulaSpecification.Owner
