module

public import LeanIntent.Required
public import RegulaSpecification.Proofs.OwedModel
public import RegulaSpecification.Proofs.Gate
public import RegulaSpecification.Meaning

@[expose] public section

namespace RegulaSpecification.Required

open Lean (Name Environment)
open LeanIntent

def ruleExplanation (rule : String) (V : Input → Name → Prop) (summary : String) :
    Explanation (ruleRecord rule V) where
  shape := Gloss.mk
    s!"Pure rule checker from admitted closed inputs to reported {rule} subjects."
    "Impure checks or reading outside the admitted closed input."
    "Any total list of subjects per admitted closed input."
    "Order and multiplicity of reported subjects."
  dom := []
  props := [Gloss.mk
    s!"Reports a subject on an admitted closed input iff {summary}."
    s!"Missing a {rule} violation or reporting a non-violating subject."
    "Different orderings or duplicate entries of the same violating subjects."
    "Order and multiplicity of reported subjects (SameReports)."]
  vocab := [
    Gloss.mk "Well-formed closed input." "Open mentions or empty claims." "Any closed non-empty claim." "Representation of closed inputs.",
    Gloss.mk s!"{rule} violation predicate." "Unviolated subjects." "Any violating subject." "None beyond predicate extension."]
  restatement := .unconfirmed
  consequences := []

def rg1001Explanation : Explanation rg1001 :=
  ruleExplanation "RG1001" Violates1001 "it is an axiom declared in a claimed module"

def rg1002Explanation : Explanation rg1002 :=
  ruleExplanation "RG1002" Violates1002 "it is a claimed constant reaching the axiom sorryAx"

def rg1003Explanation : Explanation rg1003 :=
  ruleExplanation "RG1003" Violates1003 "it is a claimed constant reaching an axiom other than a known toolchain logical axiom, sorryAx, a native-proof axiom, or a compiler-trust axiom"

def rg1004Explanation : Explanation rg1004 :=
  ruleExplanation "RG1004" Violates1004 "it is a claimed constant reaching a native-proof or compiler-trust axiom"

def rg1005Explanation : Explanation rg1005 :=
  ruleExplanation "RG1005" Violates1005 "it is a claimed constant reaching an axiom not admitted by the configured profile"

def rg1006Explanation : Explanation rg1006 :=
  ruleExplanation "RG1006" Violates1006 "it is a claimed constant that is unsafe, partial, or helper-named without an exempted form (HelperForm or CtorIdxImpl), a claimed constant whose value directly mentions a loop construct, or a claimed definition or opaque constant whose value directly mentions Lean.Order.fix"

def rg1011Explanation : Explanation rg1011 :=
  ruleExplanation "RG1011" Violates1011 "it is a claimed constant with @[implemented_by] without the exempted CtorIdxDef form or with @[extern], a claimed definition with an initialization function (@[init] or @[builtin_init]), or a constant named by an exported @[csimp] entry of a claimed module that no claimed module declares"

def rg1012Explanation : Explanation rg1012 :=
  ruleExplanation "RG1012" Violates1012 "it is a claimed definition or opaque constant whose value directly mentions a panic form"

def rg1013Explanation : Explanation rg1013 :=
  ruleExplanation "RG1013" Violates1013 "it is a claimed module not recorded as a module file"

def rg3010Explanation : Explanation rg3010 :=
  ruleExplanation "RG3010" Violates3010 "it is a claimed module file with an unallowlisted unused direct import or a module named by a stale RG3010 entry in .regula-allow.json"

def gateExplanation : Explanation gateRecord where
  shape := Gloss.mk
    "Total verdict function from an optional closed input to pass, fail, or incomplete."
    "Partial or effectful verdict computation."
    "Three-valued verdict classification."
    "None."
  dom := []
  props := [
    Gloss.mk "An unloadable build yields incomplete (RG2001)." "Passing or failing an unloadable build." "None." "None.",
    Gloss.mk "An ill-formed input yields incomplete." "Passing or failing an ill-formed input." "None." "None.",
    Gloss.mk "A well-formed input is complete and passes iff every registered rule holds." "Returning incomplete or disagreeing with AllHold." "None." "None."]
  vocab := [
    Gloss.mk "Well-formed closed input." "Open mentions or empty claims." "Any closed non-empty claim." "None."]
  restatement := .unconfirmed
  consequences := []

def languageExplanation : Explanation Language.languageRecord where
  shape := Gloss.mk
    "Total pre-build language decision from a Reading to Outcome."
    "Compiling before deciding or partial decision."
    "Four-valued Outcome classification."
    "None."
  dom := []
  props := [
    Gloss.mk "An unclosed configuration is refused." "Returning anything other than refused for an unclosed toolchain, lakefile.lean, open path, disallowed non-require key, or disallowed moreLeancArgs value." "None." "None.",
    Gloss.mk "A closed configuration with unread files is incomplete." "Returning anything other than incomplete for a closed configuration with unread files." "None." "None.",
    Gloss.mk "A closed full reading with a require dependency yields proofOnly." "Returning anything other than proofOnly for a closed full reading with a require key." "None." "None.",
    Gloss.mk "A closed full reading without require that reaches Mathlib yields proofOnly." "Returning anything other than proofOnly for a closed full reading without require that reaches Mathlib." "None." "None.",
    Gloss.mk "A closed full reading without require or Mathlib that is not covered yields incomplete." "Returning anything other than incomplete for an uncovered closed full reading without require or Mathlib." "None." "None.",
    Gloss.mk "A closed full covered reading without require or Mathlib whose files are not all admitted is refused." "Returning anything other than refused when a file fails parsing, lacks a module header, is truncated, or holds disallowed syntax or attributes." "None." "None.",
    Gloss.mk "A closed full covered reading without require or Mathlib whose files are all admitted is admitted." "Returning anything other than admitted when every prerequisite and file check holds." "None." "None."]
  vocab := [
    Gloss.mk "Closed configuration." "Unclosed non-require keys, disallowed moreLeancArgs values, wrong toolchain, lakefile.lean, or open paths." "Closed TOML packages (with or without require keys)." "None.",
    Gloss.mk "Complete reading." "Failed or partial reads (non-empty unread)." "Readings with empty unread." "None.",
    Gloss.mk "Dependency requirement." "Zero-dependency packages." "Packages with require keys." "None.",
    Gloss.mk "Mathlib import reachability." "Non-Mathlib imports." "Reached modules rooted at Mathlib." "None.",
    Gloss.mk "Covered module graph." "Empty roots, unreached roots, unread reached modules, or unclosed module names." "Fully covered closed module graphs." "None.",
    Gloss.mk "All files admitted." "Any file outside FileAdmitted." "Readings whose files are all admitted." "None.",
    Gloss.mk "Single file admitted." "Failed parses, non-module headers, truncated parses, or disallowed syntax." "Admitted module files." "None.",
    Gloss.mk "Closed module name." "Empty components, numeric components, or characters outside ASCII alphanumerics, _, and '." "Non-empty string-component module names over ASCII alphanumerics, _, and '." "None.",
    Gloss.mk "Admitted leanc argument value." "Non-string-array values or arrays containing any flag outside {-ffp-contract=off, -fno-fast-math}." "String arrays whose elements all lie in {-ffp-contract=off, -fno-fast-math}." "Flag order and repetition."]
  restatement := .unconfirmed
  consequences := []

def fullGateExplanation : Explanation Language.fullGateRecord where
  shape := Gloss.mk
    "Total full-gate sequencer mapping language outcome, build exit status, and rule verdict to report and step trace."
    "Running build or rules on non-admitted outcomes."
    "Exact report and step trace per case."
    "None."
  dom := []
  props := [
    Gloss.mk "Refused reading compiles nothing." "Running build or rules after refusal." "None." "None.",
    Gloss.mk "Incomplete reading compiles nothing." "Running build or rules after incomplete reading." "None." "None.",
    Gloss.mk "Proof-only reading compiles nothing." "Running build or rules when only proof verdict applies." "None." "None.",
    Gloss.mk "Admitted reading with passing build reports the rules verdict after read, build, and rules." "Skipping build or rules." "Any rules verdict." "None.",
    Gloss.mk "Admitted reading with failing build reports full failure after read and build." "Running rules or passing after failed build." "None." "None."]
  vocab := []
  restatement := .unconfirmed
  consequences := []

def programRecordUnitEnv : IntentRecord (List String → Regula.Effect.Prog Unit Environment UInt32) :=
  Effects.programRecord Unit Environment

def programExplanation : Explanation programRecordUnitEnv where
  shape := Gloss.mk
    "Pure effect-tree checker program from CLI arguments to exit code."
    "Unmodeled IO decisions outside the closed Op set."
    "Any Prog trace satisfying RunMeets."
    "Independent read order and non-verdict detail wording."
  dom := []
  props := [
    Gloss.mk "Every trace over every external response follows the pinned-Lean route, preparation, read-back, replay, refusal, and verdict-line contract (RunMeets)."
    "Unprepared operations, unjudged writes, missing replay, forged verdict lines, or untrue refusals."
    "Independent read order and detail-line wording."
    "Widest freedom between compliant traces."]
  vocab := [
    Gloss.mk "Non-verdict two-space detail line." "Lines not starting with two spaces." "Any line starting with two spaces." "Exact wording.",
    Gloss.mk "Reading wholly inside the closed language." "Readings outside the closed set." "Admitted closed-language readings." "None."]
  restatement := .unconfirmed
  consequences := []

def rg1001Deliverable : Deliverable (Checker Input Name) where
  record := rg1001
  explanation := rg1001Explanation
  answers := []
  keeps := trivial

def rg1002Deliverable : Deliverable (Checker Input Name) where
  record := rg1002
  explanation := rg1002Explanation
  answers := []
  keeps := trivial

def rg1003Deliverable : Deliverable (Checker Input Name) where
  record := rg1003
  explanation := rg1003Explanation
  answers := []
  keeps := trivial

def rg1004Deliverable : Deliverable (Checker Input Name) where
  record := rg1004
  explanation := rg1004Explanation
  answers := []
  keeps := trivial

def rg1005Deliverable : Deliverable (Checker Input Name) where
  record := rg1005
  explanation := rg1005Explanation
  answers := []
  keeps := trivial

def rg1006Deliverable : Deliverable (Checker Input Name) where
  record := rg1006
  explanation := rg1006Explanation
  answers := []
  keeps := trivial

def rg1011Deliverable : Deliverable (Checker Input Name) where
  record := rg1011
  explanation := rg1011Explanation
  answers := []
  keeps := trivial

def rg1012Deliverable : Deliverable (Checker Input Name) where
  record := rg1012
  explanation := rg1012Explanation
  answers := []
  keeps := trivial

def rg1013Deliverable : Deliverable (Checker Input Name) where
  record := rg1013
  explanation := rg1013Explanation
  answers := []
  keeps := trivial

def rg3010Deliverable : Deliverable (Checker Input Name) where
  record := rg3010
  explanation := rg3010Explanation
  answers := []
  keeps := trivial

def gateDeliverable : Deliverable (Option Input → Verdict) where
  record := gateRecord
  explanation := gateExplanation
  answers := []
  keeps := trivial

def languageDeliverable : Deliverable (Regula.Language.Reading → Regula.Language.Outcome) where
  record := Language.languageRecord
  explanation := languageExplanation
  answers := []
  keeps := trivial

def fullGateDeliverable : Deliverable Language.GateRun where
  record := Language.fullGateRecord
  explanation := fullGateExplanation
  answers := []
  keeps := trivial

def programDeliverable : Deliverable (List String → Regula.Effect.Prog Unit Environment UInt32) where
  record := programRecordUnitEnv
  explanation := programExplanation
  answers := []
  keeps := trivial

def runProgram : List String → Regula.Effect.Prog Unit Environment UInt32 :=
  Regula.Shell.run

def rg1001Implementation : Implementation rg1001Deliverable where
  subject := rg1001Checker
  meets := rg1001_meets

def rg1002Implementation : Implementation rg1002Deliverable where
  subject := rg1002Checker
  meets := rg1002_meets

def rg1003Implementation : Implementation rg1003Deliverable where
  subject := rg1003Checker
  meets := rg1003_meets

def rg1004Implementation : Implementation rg1004Deliverable where
  subject := rg1004Checker
  meets := rg1004_meets

def rg1005Implementation : Implementation rg1005Deliverable where
  subject := rg1005Checker
  meets := rg1005_meets

def rg1006Implementation : Implementation rg1006Deliverable where
  subject := rg1006Checker
  meets := rg1006_meets

def rg1011Implementation : Implementation rg1011Deliverable where
  subject := rg1011Checker
  meets := rg1011_meets

def rg1012Implementation : Implementation rg1012Deliverable where
  subject := rg1012Checker
  meets := rg1012_meets

def rg1013Implementation : Implementation rg1013Deliverable where
  subject := rg1013Checker
  meets := rg1013_meets

def rg3010Implementation : Implementation rg3010Deliverable where
  subject := rg3010Checker
  meets := rg3010_meets

def gateImplementation : Implementation gateDeliverable where
  subject := runChecker
  meets := run_meets

def languageImplementation : Implementation languageDeliverable where
  subject := Regula.Language.decision
  meets := Language.decision_meets

def fullGateImplementation : Implementation fullGateDeliverable where
  subject := Language.traced
  meets := Language.gate_meets

def programImplementation : Implementation programDeliverable where
  subject := runProgram
  meets := Effects.run_meets_record (L := Unit) (E := Environment)

def ruleDeliverableRecords : List (IntentRecord (Checker Input Name)) :=
  [rg1001Deliverable.record, rg1002Deliverable.record, rg1003Deliverable.record,
    rg1004Deliverable.record, rg1005Deliverable.record, rg1006Deliverable.record,
    rg1011Deliverable.record, rg1012Deliverable.record, rg1013Deliverable.record,
    rg3010Deliverable.record]

theorem ruleDeliverables_cover_registry :
    ruleDeliverableRecords = registry.map (fun p => ruleRecord p.rule.spelling p.Violates) := by
  rfl

theorem rg1001_o2 : O2 rg1001 := Witnesses.rg1001_adequate.1
theorem rg1001_o2Run : O2Run rg1001 := Witnesses.rg1001_adequate.2.1
theorem rg1001_o3 : O3 rg1001 := Witnesses.rg1001_adequate.2.2.1
theorem rg1001_o4 : O4 rg1001 := Witnesses.rg1001_adequate.2.2.2.1
theorem rg1001_o5 : O5 rg1001 (.rel SameReports) := Witnesses.rg1001_adequate.2.2.2.2

theorem rg1002_o2 : O2 rg1002 := Witnesses.rg1002_adequate.1
theorem rg1002_o2Run : O2Run rg1002 := Witnesses.rg1002_adequate.2.1
theorem rg1002_o3 : O3 rg1002 := Witnesses.rg1002_adequate.2.2.1
theorem rg1002_o4 : O4 rg1002 := Witnesses.rg1002_adequate.2.2.2.1
theorem rg1002_o5 : O5 rg1002 (.rel SameReports) := Witnesses.rg1002_adequate.2.2.2.2

theorem rg1003_o2 : O2 rg1003 := Witnesses.rg1003_adequate.1
theorem rg1003_o2Run : O2Run rg1003 := Witnesses.rg1003_adequate.2.1
theorem rg1003_o3 : O3 rg1003 := Witnesses.rg1003_adequate.2.2.1
theorem rg1003_o4 : O4 rg1003 := Witnesses.rg1003_adequate.2.2.2.1
theorem rg1003_o5 : O5 rg1003 (.rel SameReports) := Witnesses.rg1003_adequate.2.2.2.2

theorem rg1004_o2 : O2 rg1004 := Witnesses.rg1004_adequate.1
theorem rg1004_o2Run : O2Run rg1004 := Witnesses.rg1004_adequate.2.1
theorem rg1004_o3 : O3 rg1004 := Witnesses.rg1004_adequate.2.2.1
theorem rg1004_o4 : O4 rg1004 := Witnesses.rg1004_adequate.2.2.2.1
theorem rg1004_o5 : O5 rg1004 (.rel SameReports) := Witnesses.rg1004_adequate.2.2.2.2

theorem rg1005_o2 : O2 rg1005 := Witnesses.rg1005_adequate.1
theorem rg1005_o2Run : O2Run rg1005 := Witnesses.rg1005_adequate.2.1
theorem rg1005_o3 : O3 rg1005 := Witnesses.rg1005_adequate.2.2.1
theorem rg1005_o4 : O4 rg1005 := Witnesses.rg1005_adequate.2.2.2.1
theorem rg1005_o5 : O5 rg1005 (.rel SameReports) := Witnesses.rg1005_adequate.2.2.2.2

theorem rg1006_o2 : O2 rg1006 := Witnesses.rg1006_adequate.1
theorem rg1006_o2Run : O2Run rg1006 := Witnesses.rg1006_adequate.2.1
theorem rg1006_o3 : O3 rg1006 := Witnesses.rg1006_adequate.2.2.1
theorem rg1006_o4 : O4 rg1006 := Witnesses.rg1006_adequate.2.2.2.1
theorem rg1006_o5 : O5 rg1006 (.rel SameReports) := Witnesses.rg1006_adequate.2.2.2.2

theorem rg1011_o2 : O2 rg1011 := Witnesses.rg1011_adequate.1
theorem rg1011_o2Run : O2Run rg1011 := Witnesses.rg1011_adequate.2.1
theorem rg1011_o3 : O3 rg1011 := Witnesses.rg1011_adequate.2.2.1
theorem rg1011_o4 : O4 rg1011 := Witnesses.rg1011_adequate.2.2.2.1
theorem rg1011_o5 : O5 rg1011 (.rel SameReports) := Witnesses.rg1011_adequate.2.2.2.2

theorem rg1012_o2 : O2 rg1012 := Witnesses.rg1012_adequate.1
theorem rg1012_o2Run : O2Run rg1012 := Witnesses.rg1012_adequate.2.1
theorem rg1012_o3 : O3 rg1012 := Witnesses.rg1012_adequate.2.2.1
theorem rg1012_o4 : O4 rg1012 := Witnesses.rg1012_adequate.2.2.2.1
theorem rg1012_o5 : O5 rg1012 (.rel SameReports) := Witnesses.rg1012_adequate.2.2.2.2

theorem rg1013_o2 : O2 rg1013 := Witnesses.rg1013_adequate.1
theorem rg1013_o2Run : O2Run rg1013 := Witnesses.rg1013_adequate.2.1
theorem rg1013_o3 : O3 rg1013 := Witnesses.rg1013_adequate.2.2.1
theorem rg1013_o4 : O4 rg1013 := Witnesses.rg1013_adequate.2.2.2.1
theorem rg1013_o5 : O5 rg1013 (.rel SameReports) := Witnesses.rg1013_adequate.2.2.2.2

theorem rg3010_o2 : O2 rg3010 := Witnesses.rg3010_adequate.1
theorem rg3010_o2Run : O2Run rg3010 := Witnesses.rg3010_adequate.2.1
theorem rg3010_o3 : O3 rg3010 := Witnesses.rg3010_adequate.2.2.1
theorem rg3010_o4 : O4 rg3010 := Witnesses.rg3010_adequate.2.2.2.1
theorem rg3010_o5 : O5 rg3010 (.rel SameReports) := Witnesses.rg3010_adequate.2.2.2.2

theorem gate_o2 : O2 gateRecord := Witnesses.gate_adequate.1
theorem gate_o2Run : O2Run gateRecord := Witnesses.gate_adequate.2.1
theorem gate_o3 : O3 gateRecord := Witnesses.gate_adequate.2.2.1

theorem program_o2 : O2 programRecordUnitEnv := Effects.program_o2
theorem program_o2Run : O2Run programRecordUnitEnv := Effects.program_o2Run
theorem program_o3 : O3 programRecordUnitEnv := Effects.program_o3
theorem program_o4 : O4 programRecordUnitEnv := Effects.program_o4
theorem program_o5 : O5 programRecordUnitEnv .widest := Effects.program_o5

def rg1001Required : LeanIntent.Required rg1001Deliverable where
  o2 := rg1001_o2
  o2Run := .proved rg1001_o2Run
  o3 := rg1001_o3
  o4 := rg1001_o4
  freedom := .rel SameReports
  o5 := rg1001_o5
  comparison := .cases
    [⟨rg1001_cases⟩, ⟨Witnesses.rg1001_noisy⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1001."
  additional := [
    ⟨Witnesses.rg1001_adequate⟩,
    ⟨@Link.rg1001_exact⟩,
    ⟨@Link.rg1001_subject⟩,
    ⟨rg1001_meets⟩]

def rg1002Required : LeanIntent.Required rg1002Deliverable where
  o2 := rg1002_o2
  o2Run := .proved rg1002_o2Run
  o3 := rg1002_o3
  o4 := rg1002_o4
  freedom := .rel SameReports
  o5 := rg1002_o5
  comparison := .cases
    [⟨rg1002_cases⟩, ⟨Witnesses.rg1002_noisy⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1002."
  additional := [
    ⟨Witnesses.rg1002_adequate⟩,
    ⟨@Link.rg1002_exact⟩,
    ⟨@Link.rg1002_subject⟩,
    ⟨rg1002_meets⟩]

def rg1003Required : LeanIntent.Required rg1003Deliverable where
  o2 := rg1003_o2
  o2Run := .proved rg1003_o2Run
  o3 := rg1003_o3
  o4 := rg1003_o4
  freedom := .rel SameReports
  o5 := rg1003_o5
  comparison := .cases
    [⟨rg1003_cases⟩, ⟨Witnesses.rg1003_noisy⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1003."
  additional := [
    ⟨Witnesses.rg1003_adequate⟩,
    ⟨@Link.rg1003_exact⟩,
    ⟨@Link.rg1003_subject⟩,
    ⟨rg1003_meets⟩]

def rg1004Required : LeanIntent.Required rg1004Deliverable where
  o2 := rg1004_o2
  o2Run := .proved rg1004_o2Run
  o3 := rg1004_o3
  o4 := rg1004_o4
  freedom := .rel SameReports
  o5 := rg1004_o5
  comparison := .cases
    [⟨rg1004_cases⟩, ⟨Witnesses.rg1004_noisy⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1004."
  additional := [
    ⟨Witnesses.rg1004_adequate⟩,
    ⟨@Link.rg1004_exact⟩,
    ⟨@Link.rg1004_subject⟩,
    ⟨rg1004_meets⟩]

def rg1005Required : LeanIntent.Required rg1005Deliverable where
  o2 := rg1005_o2
  o2Run := .proved rg1005_o2Run
  o3 := rg1005_o3
  o4 := rg1005_o4
  freedom := .rel SameReports
  o5 := rg1005_o5
  comparison := .cases
    [⟨rg1005_cases⟩,
      ⟨Witnesses.rg1005_noisy⟩,
      ⟨rg1005_checker_injEq_guidance⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, admission, guidance, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1005."
  additional := [
    ⟨Witnesses.rg1005_adequate⟩,
    ⟨@Link.rg1005_exact⟩,
    ⟨@Link.rg1005_subject⟩,
    ⟨@Link.isInjEqDecl_iff⟩,
    ⟨@Link.profileGuidance_injEq_iff⟩,
    ⟨@Link.rg1005_injEq_guidance⟩,
    ⟨rg1005_meets⟩]

def rg1006Required : LeanIntent.Required rg1006Deliverable where
  o2 := rg1006_o2
  o2Run := .proved rg1006_o2Run
  o3 := rg1006_o3
  o4 := rg1006_o4
  freedom := .rel SameReports
  o5 := rg1006_o5
  comparison := .cases
    [⟨rg1006_cases⟩,
      ⟨Witnesses.rg1006_noisy⟩,
      ⟨@rg1006_checker_refuses_loop⟩,
      ⟨rg1006_checker_refuses_forged_name⟩,
      ⟨rg1006_checker_refuses_partial_fixpoint⟩,
      ⟨rg1006_checker_admits_fix_theorem_and_lfp⟩,
      ⟨rg1006_checker_ctorIdx⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, exemption, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1006."
  additional := [
    ⟨Witnesses.rg1006_adequate⟩,
    ⟨@Link.rg1006_exact⟩,
    ⟨@Link.rg1006_subject⟩,
    ⟨rg1006_meets⟩,
    ⟨@safe_reach_safe⟩,
    ⟨@helperForm_unreached⟩,
    ⟨@ctorIdxImpl_unreached⟩,
    ⟨Witnesses.base_safeMentionsSafe⟩,
    ⟨Witnesses.safeMentionsSafe_refutable⟩,
    ⟨@Link.rg1006_reports_named_not_partial⟩,
    ⟨@Link.rg1006_admits_helper⟩,
    ⟨@Link.rg1006_admits_ctorIdxImpl⟩]

def rg1011Required : LeanIntent.Required rg1011Deliverable where
  o2 := rg1011_o2
  o2Run := .proved rg1011_o2Run
  o3 := rg1011_o3
  o4 := rg1011_o4
  freedom := .rel SameReports
  o5 := rg1011_o5
  comparison := .cases
    [⟨rg1011_cases⟩,
      ⟨Witnesses.rg1011_noisy⟩,
      ⟨rg1011_checker_refuses_extern⟩,
      ⟨rg1011_checker_reads_definitions⟩,
      ⟨rg1011_checker_refuses_foreign_csimp⟩,
      ⟨rg1011_checker_admits_claimed_csimp⟩,
      ⟨rg1011_checker_ctorIdx⟩]
    "Rule record predates typed blind-record comparison; concrete refusal, exemption, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1011."
  additional := [
    ⟨Witnesses.rg1011_adequate⟩,
    ⟨@Link.rg1011_exact⟩,
    ⟨@Link.rg1011_subject⟩,
    ⟨@Link.rg1011_attributed⟩,
    ⟨@Link.check_eq_replaced⟩,
    ⟨@Link.rg1011_admits_neither⟩,
    ⟨@Link.rg1011_admits_ctorIdxDef⟩,
    ⟨rg1011_meets⟩]

def rg1012Required : LeanIntent.Required rg1012Deliverable where
  o2 := rg1012_o2
  o2Run := .proved rg1012_o2Run
  o3 := rg1012_o3
  o4 := rg1012_o4
  freedom := .rel SameReports
  o5 := rg1012_o5
  comparison := .cases
    [⟨rg1012_cases⟩,
      ⟨Witnesses.rg1012_noisy⟩,
      ⟨Witnesses.rg1012_admits_theorems⟩,
      ⟨Witnesses.bangNamed_hygienic⟩,
      ⟨Witnesses.not_bangNamed_query⟩,
      ⟨rg1012_checker_refuses_panic⟩]
    "Rule record predates typed blind-record comparison; concrete panic-refusal, theorem-admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1012."
  additional := [
    ⟨Witnesses.rg1012_adequate⟩,
    ⟨@Link.rg1012_exact⟩,
    ⟨@Link.rg1012_subject⟩,
    ⟨rg1012_meets⟩]

def rg1013Required : LeanIntent.Required rg1013Deliverable where
  o2 := rg1013_o2
  o2Run := .proved rg1013_o2Run
  o3 := rg1013_o3
  o4 := rg1013_o4
  freedom := .rel SameReports
  o5 := rg1013_o5
  comparison := .cases
    [⟨rg1013_cases⟩, ⟨Witnesses.rg1013_noisy⟩]
    "Rule record predates typed blind-record comparison; concrete module-header refusal, admission, and anti-vacuity case verdicts are proved in RegulaSpecification.Rules.RG1013."
  additional := [
    ⟨Witnesses.rg1013_adequate⟩,
    ⟨@Witnesses.rg1013_reads_modules⟩,
    ⟨@Link.rg1013_exact⟩,
    ⟨@Link.rg1013_subject⟩,
    ⟨rg1013_meets⟩]

def rg3010Required : LeanIntent.Required rg3010Deliverable where
  o2 := rg3010_o2
  o2Run := .proved rg3010_o2Run
  o3 := rg3010_o3
  o4 := rg3010_o4
  freedom := .rel SameReports
  o5 := rg3010_o5
  comparison := .cases
    [⟨rg3010_cases⟩,
      ⟨Witnesses.rg3010_noisy⟩,
      ⟨Witnesses.rg3010_admits_allowlisted⟩,
      ⟨Witnesses.rg3010_refuses_stale_allowEntry⟩,
      ⟨Witnesses.rg3010_refuses_unclaimed_stale_allowEntry⟩]
    "Rule record settled directly via concrete unused-import refusal, allowlisted-entry admission, stale-entry refusal (claimed and unclaimed), and anti-vacuity case verdicts in RegulaSpecification.Rules.RG3010."
  additional := [
    ⟨Witnesses.rg3010_adequate⟩,
    ⟨@Link.rg3010_exact⟩,
    ⟨@Link.rg3010_attributed⟩,
    ⟨@Link.rg3010_subject⟩,
    ⟨@Link.rg3010_pass_iff⟩,
    ⟨@UnusedImports.needs_covers_iff⟩,
    ⟨@UnusedImports.needs_clampPhases_covers_iff⟩,
    ⟨@UnusedImports.addRevPreserveNeeds_zero⟩,
    ⟨@UnusedImports.addRevPreserveNeeds_preserves_covers⟩,
    ⟨@UnusedImports.greedyRedundant_sound⟩,
    ⟨@UnusedImports.greedyRedundantSplit_spec⟩,
    ⟨@UnusedImports.greedyRedundant_dropped_mem⟩,
    ⟨@UnusedImports.greedyRedundant_partition_length⟩,
    ⟨@UnusedImports.isReservedNameCached_spec⟩,
    ⟨@UnusedImports.getDepConstName?_spec⟩,
    ⟨@UnusedImports.collectTransDeps_ok_iff⟩,
    ⟨@UnusedImports.calcModuleNeeds_ok_iff⟩,
    ⟨@UnusedImports.collectImportCandidates_ok_iff⟩,
    ⟨@UnusedImports.collectImportCandidates_preserves_init_and_importAll⟩,
    ⟨@UnusedImports.collectUnusedImports_preserves_init_and_importAll⟩,
    ⟨@UnusedImports.envUnusedClean_iff⟩,
    ⟨rg3010_meets⟩]

def gateRequired : LeanIntent.Required gateDeliverable where
  o2 := gate_o2
  o2Run := .proved gate_o2Run
  o3 := gate_o3
  o4 := gate_o4
  freedom := .eq
  o5 := gate_o5
  comparison := .cases
    [⟨Witnesses.no_claim_refused⟩,
      ⟨Witnesses.open_mention_refused⟩,
      ⟨Witnesses.always_pass_fails⟩,
      ⟨Witnesses.always_incomplete_fails⟩]
    "Gate record predates typed blind-record comparison; concrete malformed-input and anti-vacuity case verdicts are proved in RegulaSpecification.CasesGate."
  additional := [
    ⟨Witnesses.gate_adequate⟩,
    ⟨@admit_ok_iff⟩,
    ⟨@admit_error_iff⟩,
    ⟨@run_refused⟩,
    ⟨@run_complete⟩,
    ⟨@run_pass_iff⟩,
    ⟨run_meets⟩,
    ⟨registry_rules⟩,
    ⟨@findings_nil_iff⟩,
    ⟨@registered_found⟩,
    ⟨rule_spellings⟩,
    ⟨@finding_guidance_nonblank⟩,
    ⟨ruleDeliverables_cover_registry⟩]

def languageRequired : LeanIntent.Required languageDeliverable where
  o2 := Language.language_o2
  o2Run := .proved Language.language_o2Run
  o3 := Language.language_o3
  o4 := Language.language_o4
  freedom := .eq
  o5 := Language.language_o5
  comparison := .cases
    [⟨@Language.constant_fails⟩,
      ⟨@Owner.refuses_named_kinds⟩,
      ⟨@Owner.refuses_decide_native⟩,
      ⟨@Owner.refuses_lakefile_lean⟩,
      ⟨@Owner.refuses_plugin_key⟩,
      ⟨Owner.admits_library_code⟩,
      ⟨Owner.admits_expose_public_section⟩,
      ⟨Owner.admits_expose_deriving_class⟩,
      ⟨Owner.refuses_expose_meta_section⟩,
      ⟨Owner.refuses_expose_standalone_deriving⟩,
      ⟨@Owner.refuses_derivingClass_outside_classes⟩,
      ⟨Owner.admits_configuration_keys⟩,
      ⟨Owner.refuses_umbrella_linter_options⟩,
      ⟨Owner.leancArgs_eq⟩,
      ⟨Owner.leancArgKeys_eq⟩,
      ⟨Owner.admits_package_moreLeancArgs_both⟩,
      ⟨Owner.admits_package_moreLeancArgs_subsets⟩,
      ⟨Owner.admits_leanLib_moreLeancArgs⟩,
      ⟨Owner.refuses_disallowed_leancArg_flags⟩,
      ⟨Owner.refuses_nonStringArray_moreLeancArgs⟩,
      ⟨Owner.refuses_uncovered_moreLeancArgs_key⟩,
      ⟨@Owner.refuses_leanExe_moreLeancArgs⟩,
      ⟨@Owner.refuses_weakLeancArgs⟩,
      ⟨@Owner.refuses_moreLeancArgs_any_flag_outside⟩,
      ⟨@Owner.refuses_moreLeancArgs_any_nonStringArray⟩,
      ⟨Owner.refuses_require_with_bad_moreLeancArgs⟩,
      ⟨Owner.proofOnly_require_with_good_moreLeancArgs⟩]
    "Isolated blind second reading used a different subject type (specification/confirmation.md#the-language-check); settled via owner-confirmed literal refusal/admission and anti-vacuity case theorems."
  additional := [
    ⟨@Language.admitted_iff⟩,
    ⟨Language.decision_meets⟩,
    ⟨@Language.decision_admitted_iff⟩,
    ⟨@Language.mem_offenders_iff⟩,
    ⟨@Language.mem_positions_iff⟩,
    ⟨@Language.dependency_not_admitted⟩,
    ⟨@Language.mathlib_not_admitted⟩,
    ⟨@Language.bad_leancArg_not_admitted⟩,
    ⟨@Language.disallowed_leancArg_refused⟩,
    ⟨@Language.uncovered_leancArg_key_refused⟩,
    ⟨Language.refused_atoms⟩,
    ⟨Language.refused_options⟩,
    ⟨@Language.admitted_runs_no_project_code⟩]

def fullGateRequired : LeanIntent.Required fullGateDeliverable where
  o2 := Language.fullGate_o2
  o2Run := .proved Language.fullGate_o2Run
  o3 := Language.fullGate_o3
  o4 := Language.fullGate_o4
  freedom := .eq
  o5 := Language.fullGate_o5
  comparison := .cases
    [⟨@Language.build_only_after_check⟩,
      ⟨@Language.full_needs_no_mathlib⟩,
      ⟨@Language.gate_exit_zero_iff⟩]
    "Isolated blind second reading used a different subject type (specification/confirmation.md#the-language-check); settled via sequencing, Mathlib-exclusion, and exit-zero verdict theorems."
  additional := [
    ⟨Language.gate_meets⟩]

def programRequired : LeanIntent.Required programDeliverable where
  o2 := program_o2
  o2Run := .proved program_o2Run
  o3 := program_o3
  o4 := program_o4
  freedom := .widest
  o5 := program_o5
  comparison := .cases
    [⟨@Effects.outProofRun_pass⟩,
      ⟨@Effects.loadProof_spec⟩,
      ⟨Effects.outProof_model⟩,
      ⟨Effects.outProof_shadowed_model⟩,
      ⟨@Effects.outProof_empty_refused⟩,
      ⟨@Effects.outProof_both_vars_refused⟩,
      ⟨@Effects.outProof_verdict_distinct_from_full⟩,
      ⟨@Effects.outProof_emptyTarget_witness⟩,
      ⟨@Effects.outProof_noSysroot_witness⟩,
      ⟨@Effects.plainShardRun_pass⟩,
      ⟨@Effects.outProofShardRun_pass⟩,
      ⟨@Effects.shard_full_conflict_refused⟩,
      ⟨@Effects.receipt_full_conflict_refused⟩,
      ⟨@Effects.shard_missing_receipt_var_refused⟩,
      ⟨@Effects.receipt_missing_shard_var_refused⟩,
      ⟨@Effects.shard_malformed_refused⟩,
      ⟨@Effects.shard_empty_receipt_refused⟩,
      ⟨@Effects.shard_no_write_on_fail⟩,
      ⟨@Effects.shard_at_most_one_act⟩,
      ⟨@Effects.shard_symlink_refused⟩,
      ⟨@Effects.profileOfRun_nil⟩,
      ⟨@Effects.run_default_profile⟩,
      ⟨@Effects.run_plain_default_owed⟩,
      ⟨@Effects.run_multi_arg_refused⟩,
      ⟨@Effects.run_unknown_arg_refused⟩,
      ⟨@Effects.refuser_fails⟩,
      ⟨@Effects.manufacturer_fails⟩,
      ⟨@Effects.misjudge_fails⟩]
    "Isolated blind second readings gave parametric schemas rather than a same-type IntentRecord (specification/confirmation.md); differences are settled by these case, model, and anti-cheating theorems."
  additional := [
    ⟨@Effects.program_o2⟩,
    ⟨@Effects.program_o2Run⟩,
    ⟨@Effects.program_o3⟩,
    ⟨@Effects.program_o4⟩,
    ⟨@Effects.program_o5⟩,
    ⟨@Effects.constant_program_fails⟩,
    ⟨@Effects.manufacturedCopy_fails⟩,
    ⟨@Effects.manufacturedCopyAnswered_fails⟩,
    ⟨@Effects.uncheckedCopy_fails⟩,
    ⟨@Effects.uncheckedCopy_build_fails⟩,
    ⟨@Effects.act_after_readBack_fails⟩,
    ⟨@Effects.judgedCopy_stands⟩,
    ⟨@Effects.rewritten_stands⟩,
    ⟨@Effects.run_meets⟩,
    ⟨@Effects.run_meets_record⟩,
    ⟨@Effects.executed_meets⟩,
    ⟨@Effects.table_rows⟩,
    ⟨@Effects.importForRulesModules_eq⟩,
    ⟨@Effects.readAllowlist_spec⟩,
    ⟨@Effects.line_moduleImport⟩,
    ⟨@Effects.replayParallel_eq⟩,
    ⟨@Effects.replayPlanShard_eq⟩,
    ⟨@Effects.run_plain_owed⟩,
    ⟨@Effects.run_outProof_owed⟩,
    ⟨@Effects.run_full_owed⟩,
    ⟨@Effects.plain_exit_zero⟩,
    ⟨@Effects.outProof_exit_zero⟩,
    ⟨@Effects.plainShard_exit_zero⟩,
    ⟨@Effects.outProofShard_exit_zero⟩,
    ⟨@Effects.writeReceiptChecked_spec⟩,
    ⟨@Effects.full_exit_zero⟩,
    ⟨@Effects.read_what_lake_compiles⟩,
    ⟨@Effects.lake_takes_judged⟩,
    ⟨@Effects.read_no_link⟩,
    ⟨Effects.toml_moreLeancArgs_admitted_cases⟩,
    ⟨Effects.toml_moreLeancArgs_refused_attacks⟩,
    ⟨@Effects.Evidence.leancArgs_admitted⟩,
    ⟨@Effects.FullRun.leancArgs_at_consumer⟩,
    ⟨@GateProgram.shardVariable_eq⟩,
    ⟨@GateProgram.receiptOutVariable_eq⟩,
    ⟨@GateProgram.localSteps_eq⟩,
    ⟨@GateProgram.noCommentsRequest_eq⟩,
    ⟨@GateProgram.requiredQueryRequest_eq⟩,
    ⟨@GateProgram.requiredCheckRequest_eq⟩,
    ⟨@GateProgram.rootModulesTargets_eq⟩,
    ⟨@GateProgram.rootModulesQueryRequest_eq⟩,
    ⟨@GateProgram.specLeanPathRequest_eq⟩,
    ⟨@GateProgram.unusedImportBarrelRoots_eq⟩,
    ⟨@GateProgram.unusedImportAllowlist_nodup⟩,
    ⟨@GateProgram.unusedImportAllowlist_disjoint_barrels⟩,
    ⟨@GateProgram.parseModuleJsonLines_ok⟩,
    ⟨@GateProgram.checkSourceCoverage_ok_iff⟩,
    ⟨@GateProgram.findDuplicateImports_eq_nil_iff⟩,
    ⟨@GateProgram.greedyRedundant_sound⟩,
    ⟨@GateProgram.judgeUnusedImports_ok_iff⟩,
    ⟨@GateProgram.calcModuleNeeds_ok⟩,
    ⟨@GateProgram.collectTransDeps_ok⟩,
    ⟨@GateProgram.collectImportCandidates_ok⟩,
    ⟨@GateProgram.checkEnvModules_ok⟩,
    ⟨@GateProgram.checkOneRootEnv_ok⟩,
    ⟨@GateProgram.checkEnvsForRoots_ok⟩,
    ⟨@GateProgram.leanFilesOnly_io⟩,
    ⟨@GateProgram.walkLeanSources_io⟩,
    ⟨@GateProgram.checkHeadersList_clean⟩,
    ⟨@GateProgram.verifyOLeansExist_ok⟩,
    ⟨@GateProgram.checkUnusedImportsLoaded_zero⟩,
    ⟨@GateProgram.runUnusedImports_zero⟩,
    ⟨@GateProgram.runIn_zero⟩,
    ⟨@GateProgram.runLocal_zero⟩,
    ⟨@Loader.mapMPar_eq_mapM⟩,
    ⟨@Loader.findSomePar_eq_findSome⟩,
    ⟨@Loader.mapArrayPar_eq_map⟩,
    ⟨@Loader.axiomReach_eq_seq⟩,
    ⟨@Loader.usesInFast_eq_usesIn⟩,
    ⟨@Loader.sameReadOf_eq⟩,
    ⟨@Loader.unshownFast_eq_unshown⟩,
    ⟨@Meaning.run_route⟩,
    ⟨Meaning.meaning⟩]

def replayPlanExplanation : Explanation ReplayPartition.replayPlanRecord where
  shape := Gloss.mk
    "Total pure planner from a replay constant map to an acyclic topological plan and declaration batches."
    "Impure planning, dropped or altered constants, or cyclic plans."
    "Any deterministic topological plan satisfying PlanValid."
    "Independent topological tie-breaking and batch sizing."
  dom := []
  props := [
    Gloss.mk "Every accepted plan faithfully covers every safe non-partial constant and its dependencies (including stripped quotient companions) uniquely in acyclic order with exact declaration batching."
      "Missing or altered safe constants, dropped dependencies, key/name mismatches, dependency cycles, or dropped/duplicated declaration batches."
      "Any valid topological order and positive batch size."
      "Widest freedom among valid plans.",
    Gloss.mk "The empty constant map is accepted."
      "Vacuously refusing all constant maps."
      "Any valid empty plan."
      "None."]
  vocab := [
    Gloss.mk "Valid replay plan." "Plans missing or altering safe constants, omitting dependencies, holding cycles, or disagreeing on batch membership."
      "Faithfully covered, duplicate-free, acyclic plans with exact declaration batching." "Topological tie-breaking."]
  restatement := .unconfirmed
  consequences := []

def replayPlanDeliverable :
    Deliverable (Std.HashMap Name Lean.ConstantInfo → Except String Regula.ReplayPartition.ReplayPlan) where
  record := ReplayPartition.replayPlanRecord
  explanation := replayPlanExplanation
  answers := []
  keeps := trivial

def replayPlanImplementation : Implementation replayPlanDeliverable where
  subject := Regula.ReplayPartition.buildPlan
  meets := ReplayPartition.replayPlan_meets

def replayPlanRequired : LeanIntent.Required replayPlanDeliverable where
  o2 := ReplayPartition.replayPlan_o2
  o2Run := .proved ReplayPartition.replayPlan_o2Run
  o3 := ReplayPartition.replayPlan_o3
  o4 := ReplayPartition.replayPlan_o4
  freedom := .widest
  o5 := ReplayPartition.replayPlan_o5
  comparison := .cases
    [⟨@ReplayPartition.replayPlan_admits_singleton_axiom⟩,
      ⟨@ReplayPartition.validateOrder_refuses_cycle⟩,
      ⟨@ReplayPartition.planValid_no_two_cycle⟩,
      ⟨@ReplayPartition.planValid_no_constant_two_cycle⟩,
      ⟨@ReplayPartition.replayPlan_quot_companion_ordered⟩,
      ⟨@ReplayPartition.buildPlan_refuses_name_mismatch⟩,
      ⟨ReplayPartition.replayPlan_refuses_name_mismatch⟩,
      ⟨ReplayPartition.replayPlan_refuses_orphan_ctor⟩,
      ⟨ReplayPartition.replayPlan_refuses_orphan_rec⟩,
      ⟨ReplayPartition.replayPlan_always_error_fails⟩,
      ⟨ReplayPartition.replayPlan_always_empty_fails⟩,
      ⟨ReplayPartition.replayPlan_dummy_axiom_fails⟩]
    "Replay planner record settled directly via non-empty axiom admission, universal cycle and name-mismatch refusal, quotient-companion ordering, orphan constructor/recursor refusal, and degenerate constant-axiom anti-vacuity verdicts."
  additional := [
    ⟨@ReplayPartition.validateOrder_covers⟩,
    ⟨@ReplayPartition.validateOrder_nodup⟩,
    ⟨@ReplayPartition.validateOrder_acyclic_deps⟩,
    ⟨@ReplayPartition.buildBatches_partition⟩,
    ⟨@ReplayPartition.planValid_unit_fidelity⟩,
    ⟨@ReplayPartition.planValid_covers_constant⟩,
    ⟨@ReplayPartition.partition_covers⟩,
    ⟨@ReplayPartition.partition_unique_pos⟩,
    ⟨@ReplayPartition.partition_acyclic_deps⟩,
    ⟨@ReplayPartition.partition_acyclic_quot_companions⟩,
    ⟨@ReplayPartition.shard_union_unique⟩,
    ⟨@ReplayPartition.shard_union_complete⟩,
    ⟨@ReplayPartition.firstBatchError_eq_seq⟩,
    ⟨@ReplayPartition.firstBatchError_reverse_spawn⟩,
    ⟨@ReplayPartition.firstBatchError_reverse_ok_iff⟩,
    ⟨@ReplayPartition.replayMaxHeartbeats_eq⟩,
    ⟨@ReplayPartition.replayMaxHeartbeats_toNat⟩,
    ⟨@ReplayPartition.replayMaxHeartbeats_ne_zero⟩,
    ⟨@ReplayPartition.replayMaxRecDepth_eq⟩,
    ⟨@ReplayPartition.replayMaxRecDepth_toNat⟩,
    ⟨@ReplayPartition.replayMaxRecDepth_ne_zero⟩,
    ⟨@ReplayPartition.checkExpectedCtor_ok_iff⟩,
    ⟨@ReplayPartition.checkExpectedRec_ok_iff⟩,
    ⟨@ReplayPartition.checkExpectedQuot_ok_iff⟩,
    ⟨@ReplayPartition.verifyBatch_ok_iff⟩,
    ⟨@ReplayPartition.stepSpine_ok_iff⟩,
    ⟨@ReplayPartition.buildSpine_sound⟩,
    ⟨@ReplayPartition.replayParallel_checks_all_safe⟩,
    ⟨@ReplayPartition.collectUnits_eq_seq⟩,
    ⟨@ReplayPartition.buildPlanWithBatchSize_eq_seq⟩,
    ⟨ReplayPartition.replayPlan_meets⟩]

def shardReceiptExplanation : Explanation ShardReceipt.shardReceiptRecord where
  shape := Gloss.mk
    "Total pure verifier from expected profile, expected shard count, and parsed shard receipt JSON objects to a verified sharded-replay summary."
    "Impure verification, accepting malformed or inconsistent receipts, or dropping shards."
    "Any total fail-closed verifier accepting exactly ValidShardJsonSet."
    "Error message wording on refusal."
  dom := []
  props := [
    Gloss.mk "Accepts a list of receipt JSON objects with summary v if and only if each is a strict 18-key JSON object matching all 12 schema, toolchain, version, profile, route, pass-verdict, shard-count, bijection, digest, metadata-agreement, and batch-count invariants."
      "Missing or duplicate shards, unknown or mistyped JSON keys, altered environment/plan digests, mismatched profiles or routes, wrong toolchain or version, or non-pass shard verdicts."
      "Exact summary v determined by the valid receipt set."
      "Error message wording on refusal."]
  vocab := [
    Gloss.mk "Valid shard JSON set." "Receipt sets violating any of the 18-key schema or 12 cross-shard consistency invariants."
      "Complete, consistent, bijective receipt sets over 1..1024 shards." "Informational subject_dir across runners."]
  restatement := .unconfirmed
  consequences := []

def shardReceiptDeliverable :
    Deliverable (Regula.Closed.Profile → Nat → List Lean.Json → Except String Regula.ShardReceipt.VerifiedShards) where
  record := ShardReceipt.shardReceiptRecord
  explanation := shardReceiptExplanation
  answers := []
  keeps := trivial

def shardReceiptImplementation : Implementation shardReceiptDeliverable where
  subject := Regula.ShardReceipt.verifyShardReceiptsJson
  meets := ShardReceipt.shardReceipt_meets

def shardReceiptRequired : LeanIntent.Required shardReceiptDeliverable where
  o2 := ShardReceipt.shardReceipt_o2
  o2Run := .proved ShardReceipt.shardReceipt_o2Run
  o3 := ShardReceipt.shardReceipt_o3
  o4 := ShardReceipt.shardReceipt_o4
  freedom := .widest
  o5 := ShardReceipt.shardReceipt_o5
  comparison := .cases
    [⟨ShardReceipt.shardReceipt_admits_valid_2_shards⟩,
      ⟨ShardReceipt.shardReceipt_refuses_k_zero⟩,
      ⟨ShardReceipt.shardReceipt_refuses_k_too_large⟩,
      ⟨ShardReceipt.shardReceipt_refuses_missing_shard⟩,
      ⟨ShardReceipt.shardReceipt_refuses_duplicate_shard⟩,
      ⟨ShardReceipt.shardReceipt_refuses_digest_mismatch⟩,
      ⟨ShardReceipt.shardReceipt_refuses_profile_mismatch⟩,
      ⟨ShardReceipt.shardReceipt_refuses_non_pass_verdict⟩,
      ⟨ShardReceipt.shardReceipt_refuses_route_mismatch⟩,
      ⟨ShardReceipt.shardReceipt_refuses_bad_checked_batch_count⟩,
      ⟨ShardReceipt.shardReceipt_refuses_bad_lean_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_bad_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0170_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0171_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0172_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0173_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0174_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0180_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0190_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0191_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_v0200_regula_version⟩,
      ⟨ShardReceipt.shardReceipt_refuses_extra_json_key⟩,
      ⟨ShardReceipt.shardReceipt_refuses_wrong_json_type⟩,
      ⟨ShardReceipt.shardReceipt_always_error_fails⟩,
      ⟨ShardReceipt.shardReceipt_always_ok_fails⟩]
    "Shard receipt verifier record settled directly via valid 2-shard admission, all concrete refusal cases (range, missing/duplicate shard, digest/profile/route/verdict/batch-count/toolchain/version mismatch, extra/mistyped JSON keys), and anti-vacuity verdicts."
  additional := [
    ⟨@ShardReceipt.decodeReceiptJson_ok_iff⟩,
    ⟨@ShardReceipt.decodeReceiptJson_mkObj_receiptPairs⟩,
    ⟨@ShardReceipt.verifyDecodedReceipts_ok_iff⟩,
    ⟨@ShardReceipt.verifyShardReceiptsJson_ok_iff⟩,
    ⟨@ShardReceipt.verifyShardReceipts_ok_iff⟩,
    ⟨@ShardReceipt.selectShardWork_mem_iff⟩,
    ⟨@ShardReceipt.selectShardWork_size⟩,
    ⟨@ShardReceipt.sum_expectedCheckedBatches⟩,
    ⟨@ShardReceipt.replayPlanShard_union_checks_all_safe⟩,
    ⟨@ShardReceipt.shardLine_no_break⟩,
    ⟨@ShardReceipt.shardLineOn_no_break⟩,
    ⟨@ShardReceipt.shardedPassLine_no_break⟩,
    ⟨@ShardReceipt.shardedIncompleteLine_no_break⟩,
    ⟨@ShardReceipt.shard_verdict_distinct_from_proof⟩,
    ⟨@ShardReceipt.shard_verdict_distinct_from_full⟩,
    ⟨@ShardReceipt.sharded_pass_distinct_from_proof⟩,
    ⟨@ShardReceipt.sharded_incomplete_distinct_from_proof⟩,
    ⟨@ShardReceipt.sharded_pass_distinct_from_full⟩,
    ⟨@ShardReceipt.sharded_incomplete_distinct_from_full⟩,
    ⟨@ShardReceipt.sharded_pass_distinct_from_shard⟩,
    ⟨@ShardReceipt.sharded_incomplete_distinct_from_shard⟩,
    ⟨ShardReceipt.parseShardSpec_accepts_examples⟩,
    ⟨ShardReceipt.parseShardSpec_refuses_malformed⟩,
    ⟨@ShardReceipt.parseVerifyShardsArgs_ok_iff⟩,
    ⟨@ShardReceipt.verifyShardsMain_zero⟩,
    ⟨@ShardReceipt.envTableDigest_eq_seq⟩,
    ⟨@ShardReceipt.envChunk_partition⟩,
    ⟨ShardReceipt.shardReceipt_meets⟩]

def allowlistExplanation : Explanation Allowlist.allowlistRecord where
  shape := Gloss.mk
    "Total pure closed-schema decoder from parsed .regula-allow.json values to validated Tier-2 allowlist entries."
    "Impure parsing, accepting Tier-1 rules, accepting wildcards, or silently ignoring unknown keys or duplicate entries."
    "Any total fail-closed decoder accepting exactly ValidAllowlistJson."
    "Error message wording on refusal."
  dom := []
  props := [
    Gloss.mk "Accepts a JSON value with entries iff it is a closed schema_version 1 object whose allow array holds duplicate-free exact Tier-2 rule entries (RG3010 only, exact module names with no wildcards, non-blank reason)."
      "Accepting any Tier-1 rule ID, wildcard module name, blank reason, unknown or duplicate JSON key, duplicate (rule, module, imported) entry, or wrong schema_version."
      "Exact entry list determined by the JSON value."
      "Error message wording on refusal."]
  vocab := [
    Gloss.mk "Valid allowlist JSON." "JSON values violating closed-schema keys, schema_version 1, Tier-2-only rule IDs, exact module names, non-blank reasons, or entry uniqueness."
      "Closed-schema v1 Tier-2 allowlist JSON objects." "Key order within JSON objects."]
  restatement := .unconfirmed
  consequences := []

def allowlistDeliverable : Deliverable (Lean.Json → Except String (List Regula.Closed.AllowEntry)) where
  record := Allowlist.allowlistRecord
  explanation := allowlistExplanation
  answers := []
  keeps := trivial

def allowlistImplementation : Implementation allowlistDeliverable where
  subject := Regula.Closed.decodeAllowlistJson
  meets := Allowlist.allowlist_meets

def allowlistRequired : LeanIntent.Required allowlistDeliverable where
  o2 := Allowlist.allowlist_o2
  o2Run := .proved Allowlist.allowlist_o2Run
  o3 := Allowlist.allowlist_o3
  o4 := Allowlist.allowlist_o4
  freedom := .widest
  o5 := Allowlist.allowlist_o5
  comparison := .cases
    [⟨Allowlist.allowlist_admits_empty⟩,
      ⟨Allowlist.allowlist_admits_valid_rg3010⟩,
      ⟨Allowlist.allowlist_refuses_all_tier1_rules⟩,
      ⟨Allowlist.allowlist_refuses_wildcards⟩,
      ⟨Allowlist.allowlist_refuses_blank_reason⟩,
      ⟨Allowlist.allowlist_refuses_unknown_top_key⟩,
      ⟨Allowlist.allowlist_refuses_unknown_entry_key⟩,
      ⟨Allowlist.allowlist_refuses_duplicate_entry⟩,
      ⟨Allowlist.allowlist_refuses_bad_schema_version⟩,
      ⟨Allowlist.allowlist_always_error_fails⟩,
      ⟨Allowlist.allowlist_always_empty_fails⟩]
    "Allowlist decoder record settled directly via empty and valid RG3010 admission, universal Tier-1/wildcard/blank-reason/unknown-key/duplicate-entry/bad-schema refusal, and anti-vacuity verdicts in RegulaSpecification.Proofs.Allowlist."
  additional := [
    ⟨@Allowlist.decodeAllowEntry_ok_iff⟩,
    ⟨@Allowlist.decodeAllowEntries_ok_iff⟩,
    ⟨@Allowlist.decodeAllowlistJson_ok_iff⟩,
    ⟨@Allowlist.parseAllowlist_ok_iff⟩,
    ⟨@Allowlist.parseExactModuleName_eq_some_iff⟩,
    ⟨@Allowlist.parseExactModuleName_closed⟩,
    ⟨Allowlist.allowlistFileName_eq⟩,
    ⟨@Allowlist.allowlist_refuses_non_tier2_rule⟩,
    ⟨Allowlist.tier2RuleSpellings_eq_registry⟩,
    ⟨@Allowlist.tier1_not_in_tier2⟩,
    ⟨@Allowlist.reserved_not_in_tier2⟩,
    ⟨Allowlist.allowlist_meets⟩]

end RegulaSpecification.Required
