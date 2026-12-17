module

public import RegulaSpecification.Proofs.Behaviour
public import RegulaSpecification.Proofs.Occurrences
meta import Lean.Elab.Command
import all Init.Prelude
import all Regula.LanguageSet
import all Regula.Verdict

@[expose] public section

namespace RegulaSpecification.Assumptions

open Lean (Name)

inductive Owner where
  | lean
  | lake
  | os
  | operator
  deriving DecidableEq, Repr

inductive Platform where
  | macOS
  | ubuntu
  deriving DecidableEq, Repr

inductive Source where
  | file (path : String) (lines : String)
  | component (dir : String)
  | manual (page : String)
  deriving DecidableEq, Repr

inductive Assumption where
  | kernel
  | h6
  | replay
  | compiler
  | ctorIdxTag
  | h1
  | h2
  | usedConstants
  | leanImport
  | leanVersion
  | platform
  | lakeLoad
  | h3
  | h5
  | lakeCommands
  | lakeStart
  | h4
  | files
  | processes
  | shardTransport
  deriving DecidableEq, Repr

inductive Unreached where
  | noEvaluation
  | definition
  | refused
  | verso
  | server
  | lakeLint
  | toolchainOnly
  deriving DecidableEq, Repr

structure Exclusion where
  path : String
  lines : String
  reason : Unreached
  detail : String
  deriving DecidableEq, Repr

namespace Assumption

def owner : Assumption → Owner
  | kernel | h6 | replay | compiler | ctorIdxTag | h1 | h2 | usedConstants | leanImport | leanVersion | platform => .lean
  | lakeLoad | h3 | h5 | lakeCommands | lakeStart => .lake
  | h4 | files | processes => .os
  | shardTransport => .operator

def platforms : Assumption → List Platform
  | platform | h4 | files | processes => [.macOS, .ubuntu]
  | _ => []

theorem os_on_platform (a : Assumption) (h : a.owner = .os) : a.platforms ≠ [] := by
  cases a <;> simp_all [owner, platforms]

def ModuleDataComplete (f : Regula.Load.Facts) : Prop :=
  f.env.header.moduleData.size = f.modules.size

def ImportedMapComplete (env : Lean.Environment) : Prop :=
  ∀ n, (Regula.Load.importedMap env)[n]? = env.constants.map₁.find? n

def sources : Assumption → List Source
  | kernel => [.component "src/kernel/"]
  | h6 => [.file "src/kernel/type_checker.cpp" "110-117", .file "src/kernel/type_checker.h" "124-125",
      .file "src/kernel/environment.cpp" "160, 185, 200, 219"]
  | replay => [
      .file "src/Lean/Environment.lean" "213-230, 275-352, 1871-1884",
      .file "src/Lean/Message.lean" "893-896",
      .file "src/Lean/ConstMap.lean" "56-80",
      .file "src/Lean/Util/FoldConsts.lean" "16-56, 67-74",
      .file "src/kernel/environment.h" "59-103",
      .file "src/kernel/environment.cpp" "131-154, 156-228, 275-305",
      .file "src/kernel/kernel_exception.h" "204-216",
      .file "src/kernel/type_checker.h" "23-64",
      .file "src/kernel/type_checker.cpp" "27-52, 69-120, 321-322, 382-429, 456-458, 1111-1141, 1252-1278",
      .file "src/kernel/inductive.cpp" "790-868, 1282-1392",
      .file "src/kernel/quot.cpp" "19-104",
      .file "src/library/constants.cpp" "12-15",
      .file "src/Lean/Expr.lean" "631-633, 812-820",
      .file "src/runtime/interrupt.cpp" "17-116",
      .file "src/runtime/sharecommon.h" "21-56",
      .file "src/runtime/object.cpp" "680-696, 793-850, 884-921, 993-1009, 1123-1148, 1210-1218",
      .file "src/Init/Core.lean" "645, 657, 684-686",
      .file "src/Init/System/CancelToken.lean" "31-38, 48-66"]
  | compiler => [
      .component "src/Lean/Compiler/",
      .component "src/runtime/",
      .file "src/Init/System/IO.lean" "40",
      .file "src/Init/Util.lean" "162-163",
      .file "src/Init/Core.lean" "645, 657, 684-686"]
  | ctorIdxTag => [.file "src/Lean/Meta/Constructions/CtorIdx.lean" "40-141",
      .file "src/Lean/Meta/Constructions/CasesOn.lean" "17, 28-33, 71-81",
      .file "src/Lean/MetavarContext.lean" "1350-1367",
      .file "src/Lean/Expr.lean" "1634-1659, 1692-1701",
      .file "src/Lean/Environment.lean" "757-759, 3332-3333",
      .file "src/Lean/Compiler/LCNF/Util.lean" "40-53", .file "src/Init/Prelude.lean" "1389-1390",
      .file "src/include/lean/lean.h" "764-770"]
  | h1 => [.file "src/Lean/Language/Lean.lean" "595-601", .file "src/Lean/Parser/Extension.lean" "672-677, 830",
      .file "src/Lean/Parser/Module.lean" "140, 151, 162", .file "src/Lean/Elab/Open.lean" "91, 97, 110",
      .file "src/Lean/Elab/BuiltinCommand.lean" "63", .file "src/Lean/Environment.lean" "2508-2590",
      .file "src/Lean/Elab/Frontend.lean" "287", .file "src/Lean/Shell.lean" "509", .file "src/Lean/Language/Lean.lean" "451",
      .file "src/Lean/DocString/Parser.lean" "2250-2251, 2275-2282", .file "src/Lean/Parser/Term.lean" "214-215",
      .file "src/Lean/Parser/Command.lean" "60-61", .file "src/Lean/DocString/Extension.lean" "116, 121"]
  | h2 => [.file "src/Lean/Elab/BuiltinEvalCommand.lean" "195, 201, 226, 227, 297, 302, 307, 315, 324, 334",
      .file "src/Lean/Elab/BuiltinNotation.lean" "588, 594",
      .file "src/Lean/Elab/BuiltinTerm.lean" "432", .file "src/Lean/Elab/Tactic/BuiltinTactic.lean" "686",
      .file "src/Lean/Elab/Tactic/Guard.lean" "163", .file "src/Lean/Meta/Native.lean" "57, 67",
      .file "src/Lean/Elab/Tactic/Config.lean" "24, 151", .file "src/Lean/Elab/ConfigEval.lean" "54",
      .file "src/Lean/Elab/ConfigEval/Basic.lean" "24, 27, 42, 48, 53", .file "src/Lean/Elab/ConfigEval/Commands.lean" "42",
      .file "src/Lean/Elab/ConfigEval/DeriveEvalExpr.lean" "48, 61, 68, 109, 113, 125",
      .file "src/Lean/Elab/ConfigEval/DeriveEvalTerm.lean" "117, 133, 140",
      .file "src/Lean/Elab/ConfigEval/Instances.lean"
        "118, 122, 126, 130, 134, 138, 142, 146, 150, 154, 251, 255, 259, 263, 267, 271, 275, 279, 283",
      .file "src/Lean/Elab/ConfigEval/Types.lean" "40, 46, 66, 73",
      .file "src/Lean/Elab/Tactic/Try.lean" "1037", .file "src/Lean/Elab/Util.lean" "108",
      .file "src/Lean/KeyedDeclsAttribute.lean" "66, 125, 166, 170", .file "src/Lean/Meta/Tactic/Simp/Simproc.lean" "130, 132",
      .file "src/Lean/Attributes.lean" "486", .file "src/Lean/Elab/DocString.lean" "1300, 1307, 1358, 1382, 1402, 1421",
      .file "src/Lean/Linter/MissingDocs.lean" "43, 46", .file "src/Lean/Linter/UnusedVariables.lean" "143",
      .file "src/Lean/Compiler/LCNF/Simp/ConstantFold.lean" "808", .file "src/Lean/Compiler/LCNF/PassManager.lean" "217",
      .file "src/Lean/Compiler/IR/Meta.lean" "52", .file "src/Lean/Environment.lean" "3002, 3100, 3102, 3109"]
  | usedConstants => [.file "src/Lean/Util/FoldConsts.lean" "51-56"]
  | leanImport => [.file "src/Lean/Environment.lean" "108-110, 162-174, 309-313, 319-325, 757-760, 762-766, 902-903, 1017-1019, 1407-1408, 2011-2017, 2138-2141, 2247, 2258-2263, 2279-2295, 2417-2434, 2462-2468, 2479-2480, 2494-2495, 2508-2520, 2581-2583, 2796-2797, 2801-2805, 2813-2835, 2845-2848, 2852, 2883",
      .file "src/Lean/ConstMap.lean" "17-48, 56-91",
      .file "src/Lean/ConstTrie.lean" "39-42, 175-190, 216-240, 251-346, 539-571, 592-604, 633-638",
      .file "src/library/const_cache.cpp" "11-41, 210-294",
      .file "src/Lean/ExtraModUses.lean" "20-38, 56-77, 120-129",
      .file "src/Lean/Compiler/MetaAttr.lean" "16-62",
      .file "src/Lean/EnvExtension.lean" "241-245",
      .file "src/Lean/ResolveName.lean" "59-70",
      .file "src/Lean/Data/Json/Parser.lean" "226-241, 300-303",
      .file "src/Lean/Compiler/CSimpAttr.lean" "40-89, 105-114",
      .file "src/Lean/Compiler/ImplementedByAttr.lean" "68-69", .file "src/Lean/Compiler/ExternAttr.lean" "75-76, 119-120",
      .file "src/Lean/Compiler/InitAttr.lean" "64-94, 116, 125, 127-142",
      .file "src/Lean/Attributes.lean" "183-188, 294-298, 308-315, 325-328, 342-357",
      .file "src/Lean/Util/Path.lean" "141-155", .file "src/Lean/Elab/Import.lean" "26-27, 141-160",
      .file "src/Lean/Elab/Frontend.lean" "294-313", .file "src/Lean/Language/Lean.lean" "502-505",
      .file "src/Lean/Parser/Extension.lean" "409",
      .file "src/Lean/ScopedEnvExtension.lean" "17-19, 40-47, 155-171, 177-180, 263-295, 351-385"]
  | leanVersion => [.file "src/Init/Meta/Defs.lean" "37, 57"]
  | platform => [.file "src/Init/System/Platform.lean" "39, 44", .file "src/Init/System/FilePath.lean" "128"]
  | lakeLoad => [.file "src/lake/Lake/Load/Workspace.lean" "31-47, 61", .file "src/lake/Lake/Load/Package.lean" "100-105",
      .file "src/lake/Lake/Load/Config.lean" "31, 44", .file "src/lake/Lake/Load/Toml.lean" "51-52, 363-370, 390-401, 448-466, 477-478, 486-498, 537, 542",
      .file "src/lake/Lake/Config/Module.lean" "63-67, 88-91, 204-205, 210-211",
      .file "src/Lean/Util/Path.lean" "34-41",
      .file "src/lake/Lake/Config/LeanConfig.lean" "117-121, 155, 188",
      .file "src/lake/Lake/Config/PackageConfig.lean" "28",
      .file "src/lake/Lake/Config/LeanLib.lean" "24, 34-35, 218-219, 233-234",
      .file "src/lake/Lake/Config/LeanLibConfig.lean" "21, 46, 100, 140",
      .file "src/lake/Lake/Config/LeanExeConfig.lean" "18",
      .file "src/lake/Lake/Config/LeanExe.lean" "22-23, 30, 46, 49-51, 72",
      .file "src/lake/Lake/Config/Package.lean" "69, 339-340, 363-364, 371-372",
      .file "src/lake/Lake/Config/Workspace.lean" "281-282, 358-359, 393-394", .file "src/lake/Lake/Config/Glob.lean" "53-59",
      .file "src/lake/Lake/Config/InstallPath.lean" "129, 197-201, 273", .file "src/lake/Lake/Config/Env.lean" "74-76, 165, 186-187, 255, 263",
      .file "src/lake/Lake/Toml/Load.lean" "20", .file "src/lake/Lake/Toml/Decode.lean" "117-122, 166-174"]
  | h3 => [.file "src/lake/Lake/Build/Package.lean" "46-62", .file "src/lake/Lake/Build/Module.lean" "50-61",
      .file "src/lake/Lake/Config/Workspace.lean" "281-282", .file "src/lake/Lake/Config/Module.lean" "42-43"]
  | h5 => [.file "src/lake/Lake/CLI/Main.lean" "49, 141", .file "src/lake/Lake/Load/Config.lean" "44",
      .file "src/lake/Lake/Load/Package.lean" "109-117", .file "src/lake/Lake/Util/IO.lean" "123-137"]
  | lakeCommands => [.file "src/lake/Lake/CLI/Main.lean" "318, 1062-1085", .file "src/lake/Lake/Build/Run.lean" "114-118",
      .file "src/lake/Lake/Build/Library.lean" "77-79, 85-87", .file "src/lake/Lake/Build/Module.lean" "1494-1535",
      .file "src/lake/Lake/Build/Common.lean" "874-901", .file "src/lake/Lake/Build/Actions.lean" "107-115"]
  | lakeStart => [.file "src/lake/Lake/CLI/Actions.lean" "20-30, 89-100",
      .file "src/lake/Lake/Config/Workspace.lean" "374-375, 411-412, 419-433", .file "src/lake/Lake/Config/Env.lean" "188, 289-304",
      .file "src/lake/Lake/Config/InstallPath.lean" "161-165", .file "src/lake/Lake/Config/Package.lean" "231-232, 389-390",
      .file "src/lake/Lake/Util/NativeLib.lean" "35-41", .file "src/lake/Lake/CLI/Main.lean" "48-49, 134-141"]
  | h4 => [.file "src/Init/System/IO.lean" "875-880", .file "src/runtime/io.cpp" "1085", .manual "realpath(3)"]
  | files => [.file "src/Init/System/IO.lean" "950, 1065-1067, 1163, 1236-1240, 1323, 1342-1349",
      .file "src/runtime/io.cpp" "434, 1198, 1218, 1326, 1410", .manual "open(2)", .manual "stat(2)", .manual "mkdir(2)",
      .manual "mktemp(3)", .manual "mkdtemp(3)"]
  | processes => [.file "src/Init/System/IO.lean" "1452-1512, 1556, 1571", .file "src/runtime/io.cpp" "1034",
      .file "src/runtime/uv/process.cpp" "60-79, 104-141, 152-185, 237-253, 270-308, 312-399, 402-411",
      .manual "env(1)", .manual "posix_spawn(2)", .manual "fork(2)", .manual "execve(2)",
      .manual "waitpid(2)", .manual "getenv(3)", .manual "dyld(1)", .manual "ld.so(8)"]
  | shardTransport => [
      .file "src/Lean/Data/Json/Parser.lean" "226-241, 300-303",
      .file "src/Lean/Data/Json/Printer.lean" "36-92",
      .file "src/Lean/Data/Name.lean" "85-115",
      .file "src/Init/Data/String/Defs.lean" "79-80",
      .file "src/Lean/Expr.lean" "480-522, 546-549, 812-820",
      .file "src/Init/Data/ByteArray/Basic.lean" "159-161",
      .file "src/Init/Core.lean" "645, 657, 684-686",
      .file "src/runtime/object.cpp" "1123-1148",
      .manual "FIPS 180-4 (SHA-256)"]

theorem sources_ne_nil (a : Assumption) : a.sources ≠ [] := by
  cases a <;> nofun

theorem verso_options_not_admitted :
    `doc.verso ∉ Regula.Language.options ∧ `doc.verso.module ∉ Regula.Language.options := by
  decide

def excluded : Assumption → List Exclusion
  | h2 =>
    [⟨"src/Init/Grind/Ring/Kronecker.lean",
        "765, 769-773, 776, 782, 786, 791, 795, 799, 805, 811, 813-814, 816-817, 819, 822, 833-834, 978",
        .noEvaluation, "an arithmetic helper `Expr.evalConst` over polynomial expressions"⟩,
      ⟨"src/Lean/Compiler/InitAttr.lean", "229", .refused,
        "the command `initialize` and the attribute `init`; on import it runs only the toolchain's own initializers"⟩,
      ⟨"src/Lean/CoreM.lean", "957", .noEvaluation, "a comment"⟩,
      ⟨"src/Lean/Data/Html/Elab.lean", "142", .refused, "the command `#html`, which calls `elabEvalCore`"⟩,
      ⟨"src/Lean/DocString/Markdown.lean", "548, 558", .refused,
        "the attributes `doc_inline_md` and `doc_block_md`, for elements of a Verso doc comment"⟩,
      ⟨"src/Lean/Elab/DeprecatedSyntax/Basic.lean", "64", .toolchainOnly,
        "replacement macros of `deprecated_syntax`; a project's needs the command `deprecated_syntax`"⟩,
      ⟨"src/Lean/Elab/DocString/Builtin/Keywords.lean", "203, 286", .verso, "a role of a Verso doc comment"⟩,
      ⟨"src/Lean/Elab/DocString/Builtin/Postponed.lean", "87", .verso,
        "a deferred check of a Verso doc comment, whose handlers the attribute `deferred_doc_check` registers"⟩,
      ⟨"src/Lean/Elab/ErrorExplanation.lean", "107", .refused, "the command `register_error_explanation`"⟩,
      ⟨"src/Lean/Elab/Eval.lean", "17, 22", .definition, "`Lean.Elab.Term.evalTerm`"⟩,
      ⟨"src/Lean/Elab/Tactic/VCGen/FrameProcAttr.lean", "29", .toolchainOnly,
        "frame procedures of `vcgen`; a project's needs the attribute `frameproc`"⟩,
      ⟨"src/Lean/Idbg.lean", "237, 239", .refused, "the term `idbg`"⟩,
      ⟨"src/Lean/LibrarySuggestions/Basic.lean", "508", .refused,
        "the command `set_library_suggestions`, read by tactics such as `exact?`"⟩,
      ⟨"src/Lean/Linter/CodeQuality/Frontend.lean", "48", .lakeLint, "the attribute `package_code_quality_check`"⟩,
      ⟨"src/Lean/Linter/EnvLinter/Basic.lean", "59", .refused,
        "the attribute `builtin_env_linter` and the commands that run environment linters"⟩,
      ⟨"src/Lean/Meta/Eval.lean", "48, 50, 55, 57, 61", .definition, "`Lean.Meta.evalExpr` and its variants"⟩,
      ⟨"src/Lean/Meta/Sym/Arith/EvalNum.lean", "19, 20", .noEvaluation, "a module docstring"⟩,
      ⟨"src/Lean/Meta/Tactic/BVDecide/Reflect/ReifiedLemmas.lean", "58, 59, 68, 88, 89, 98", .noEvaluation,
        "a local name for an expression"⟩,
      ⟨"src/Lean/Meta/Tactic/BVDecide/Reflect/SatAtBVLogical.lean", "73, 76", .noEvaluation,
        "a local name for an expression"⟩,
      ⟨"src/Lean/Meta/Tactic/Cbv/CbvSimproc.lean", "162", .toolchainOnly,
        "simprocs of `cbv`; a project's needs the command `cbv_simproc`"⟩,
      ⟨"src/Lean/Meta/Tactic/Simp/Types.lean", "411", .noEvaluation, "a docstring"⟩,
      ⟨"src/Lean/MonadEnv.lean", "181, 185, 187, 190", .definition, "`Lean.evalConst` and `Lean.evalConstCheck`"⟩,
      ⟨"src/Lean/Parser/Extension.lean", "275, 278, 281, 285", .toolchainOnly,
        "parsers; a project's needs `syntax` or a parser attribute"⟩,
      ⟨"src/Lean/Parser/Term.lean", "881, 882, 883", .noEvaluation, "a docstring"⟩,
      ⟨"src/Lean/ParserCompiler.lean", "156, 157", .refused, "the parser attributes, which `syntax` applies"⟩,
      ⟨"src/Lean/ParserCompiler/Attribute.lean", "53", .refused,
        "the attributes `combinator_formatter` and `combinator_parenthesizer`"⟩,
      ⟨"src/Lean/PostprocessTraces/Basic.lean", "238, 243, 245", .refused,
        "the scoped commands of `Lean.PostprocessTraces` (`postprocess_traces`, `#postprocess_traces`)"⟩,
      ⟨"src/Lean/PrettyPrinter/Basic.lean", "27", .toolchainOnly,
        "parser descriptions of syntax kinds; a project's needs `syntax` or `notation`"⟩,
      ⟨"src/Lean/PrettyPrinter/Delaborator/Builtins.lean", "1545", .toolchainOnly,
        "the tactic of an `autoParam`; a project's `autoParam` is refused"⟩,
      ⟨"src/Lean/Server/CodeActions/Attr.lean", "35, 70", .server, "code actions"⟩,
      ⟨"src/Lean/Server/CodeActions/Basic.lean", "111", .server, "code action providers"⟩,
      ⟨"src/Lean/Server/Rpc/RequestHandling.lean", "31", .server, "remote procedures of the server"⟩,
      ⟨"src/Lean/Util/TestExtern.lean", "34", .refused, "the command `test_extern`"⟩,
      ⟨"src/Lean/Widget/UserWidget.lean", "20, 26, 246", .server,
        "widgets of the infoview, which commands and attributes that the tables refuse declare"⟩,
      ⟨"src/lake/Lake/DSL/Meta.lean", "31, 54", .refused, "`lakefile.lean`"⟩,
      ⟨"src/lake/Lake/DSL/VerLit.lean", "85", .refused, "`lakefile.lean`"⟩,
      ⟨"src/lake/Lake/Load/Lean/Eval.lean", "24, 36, 43, 47, 87, 101, 129, 135, 141, 149, 189, 192, 195", .refused,
        "`lakefile.lean`, of which the full gate's tree holds none (`Reason.configShadowed`)"⟩]
  | _ => []

def formal : Assumption → List Name
  | h1 | h2 => [``Language.LeanBehaviour]
  | h3 => [``Effects.LakeBehaviour]
  | h4 => [``Effects.RealPathBehaviour, ``Effects.OneRealPath]
  | h5 => [``Effects.LakeSelection]
  | h6 => [``SafeMentionsSafe]
  | usedConstants => [``Loader.UsedConstantsComplete]
  | leanImport => [``ModuleDataComplete, ``ImportedMapComplete]
  | _ => []

def readAt : Assumption → String × String
  | kernel => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h6 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | replay => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | compiler => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | ctorIdxTag => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h1 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h2 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | usedConstants => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | leanImport => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | leanVersion => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | platform => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | lakeLoad => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h3 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h5 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | lakeCommands => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | lakeStart => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | h4 => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | files => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | processes => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")
  | shardTransport => ("4.37.1", "6be762c4573d467cf3159beda61a8e74cc269a36")

theorem readAt_pinned (a : Assumption) : a.readAt = Regula.Closed.pinnedLean := by
  cases a <;> rfl

def ofOp {L E : Type} : Regula.Effect.Op L E → List Assumption
  | .leanVersion => [leanVersion]
  | .getEnv _ => [processes, lakeStart]
  | .realPath _ => [h4]
  | .readFile _ => [files]
  | .symlinkMetadata _ => [files]
  | .writeFile _ _ => [files]
  | .createDirAll _ => [files]
  | .createTempDir => [files]
  | .removeDirAll _ => [files]
  | .println _ => [processes]
  | .flush => [processes]
  | .parseHeader _ => [h1]
  | .parseCommand .. => [h1, h2]
  | .findOLean .. => [leanImport]
  | .importForRules .. => [leanImport, usedConstants]
  | .importForParser .. => [leanImport, h1]
  | .kernelReplay _ => [replay, kernel, h6]
  | .kernelReplayShard _ _ => [replay, kernel, h6]
  | .parseToml _ => [lakeLoad]
  | .lakeInstall _ => [lakeLoad]
  | .loadWorkspace .. => [lakeLoad]
  | .loadRoot .. => [lakeLoad]
  | .libModules _ => [lakeLoad]
  | .runLake .. => [processes, lakeCommands, h3, h5]

theorem ofOp_ne_nil {L E : Type} (o : Regula.Effect.Op L E) : ofOp o ≠ [] := by
  cases o <;> nofun

end Assumption

inductive Route where
  | proof
  | full
  | outOfTreeProof
  | proofShard
  | outOfTreeProofShard
  | verifyShards
  deriving DecidableEq, Repr

namespace Route

open Assumption

def relies : Route → List Assumption
  | proof => [lakeStart, compiler, ctorIdxTag, platform, lakeCommands]
  | full => [lakeStart, compiler, ctorIdxTag, platform]
  | outOfTreeProof => [lakeStart, compiler, ctorIdxTag, platform, lakeCommands]
  | proofShard => [lakeStart, compiler, ctorIdxTag, platform, lakeCommands, shardTransport]
  | outOfTreeProofShard => [lakeStart, compiler, ctorIdxTag, platform, lakeCommands, shardTransport]
  | verifyShards => [compiler, leanVersion, files, processes, shardTransport]

theorem relies_ne_nil (r : Route) : r.relies ≠ [] := by
  cases r <;> nofun

end Route

theorem each_relied_on (a : Assumption) :
    (∃ o : Regula.Effect.Op Unit Unit, a ∈ Assumption.ofOp o) ∨ (∃ r : Route, a ∈ r.relies) ∨ a.formal ≠ [] := by
  cases a
  · exact .inl ⟨.kernelReplay {}, by decide⟩
  · exact .inl ⟨.kernelReplay {}, by decide⟩
  · exact .inl ⟨.kernelReplay {}, by decide⟩
  · exact .inr (.inl ⟨.full, by decide⟩)
  · exact .inr (.inl ⟨.full, by decide⟩)
  · exact .inl ⟨.parseHeader (Lean.Parser.mkInputContext "" ""), by decide⟩
  · exact .inl ⟨.parseCommand (Lean.Parser.mkInputContext "" "") () {} {}, by decide⟩
  · exact .inl ⟨.importForRules [] #[], by decide⟩
  · exact .inl ⟨.findOLean [] .anonymous, by decide⟩
  · exact .inl ⟨.leanVersion, by decide⟩
  · exact .inr (.inl ⟨.full, by decide⟩)
  · exact .inl ⟨.loadRoot "" "", by decide⟩
  · exact .inl ⟨.runLake "" "" [], by decide⟩
  · exact .inl ⟨.runLake "" "" [], by decide⟩
  · exact .inl ⟨.runLake "" "" [], by decide⟩
  · exact .inl ⟨.getEnv "", by decide⟩
  · exact .inl ⟨.realPath "", by decide⟩
  · exact .inl ⟨.readFile "", by decide⟩
  · exact .inl ⟨.flush, by decide⟩
  · exact .inr (.inl ⟨.verifyShards, by decide⟩)

run_cmd do
  unless (Lean.versionString, Lean.githash) == Regula.Closed.pinnedLean do
    Lean.throwError m!"this is Lean {Lean.versionString} ({Lean.githash}), and Regula.Closed.pinnedLean and each entry of \
      RegulaSpecification.Assumptions.Assumption name {Regula.Closed.pinnedLean}: read each entry's sources again at this \
      release, then change its record, `Assumption.readAt` and `Regula.Closed.pinnedLean`"

end RegulaSpecification.Assumptions
