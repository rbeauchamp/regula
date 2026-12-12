module

public import RegulaSpecification.Proofs.ShardReceipt
public import RegulaSpecification.Proofs.ShellLoad
import all Regula.Language
import all Regula.Reader
import all Regula.Shell
import all Regula.Verdict

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name)
open System (FilePath)
open Regula.Effect
open Regula.Reader
open Regula.Shell
open Regula.Language
open Regula.Closed (detailText)

variable {L E : Type}

def Details (t : List (Event L E)) : Prop :=
  (∀ e ∈ t, e.isOnlySaying = true) ∧ ∀ l ∈ printed t, IsDetail l

theorem printed_append (a b : List (Event L E)) : printed (a ++ b) = printed a ++ printed b := by
  simp [printed]

theorem serialized_split (t : List (Event L E)) :
    (serialized t).splitOn '\n' = (printed t).map String.toList ++ [[]] := by
  unfold serialized printed
  generalize t.filterMap Event.line? = texts
  induction texts with
  | nil => simp
  | cons text rest ih =>
    simp only [List.flatMap_cons, String.toList_push, List.append_assoc, List.singleton_append] at ih ⊢
    rw [List.splitOn_append_cons_self]
    simpa [List.map_flatMap, Function.comp_def, List.map_map, List.append_assoc] using
      congrArg ((text.toList.splitOn '\n') ++ ·) ih

theorem detailText_no_break (s : String) :
    '\n' ∉ (detailText s).toList ∧ '\r' ∉ (detailText s).toList := by
  simp only [detailText, String.toList_ofList, List.mem_flatMap]
  constructor <;> rintro ⟨c, _, hc⟩ <;>
    split at hc <;> (try split at hc) <;> simp_all <;> subst c <;> contradiction

theorem detailText_lines (s : String) :
    (("  " ++ detailText s).toList.splitOn '\n').map String.ofList = ["  " ++ detailText s] := by
  rw [List.splitOn_eq_singleton (by simpa using (detailText_no_break s).1)]
  simp only [List.map_singleton, String.ofList_toList]

theorem line_constant (rule : String) (name m : Name) (detail : String)
    (guidance : Regula.Closed.Guidance) :
    Regula.Shell.line { rule, subject := .constant name m, detail, guidance } =
      s!"{rule} {name} (module {m}): {detail}" := by rfl

theorem line_module (rule : String) (name : Name) (detail : String)
    (guidance : Regula.Closed.Guidance) :
    Regula.Shell.line { rule, subject := .module name, detail, guidance } =
      s!"{rule} {name}: {detail}" := by rfl

theorem line_moduleImport (rule : String) (m imp : Name) (detail : String)
    (guidance : Regula.Closed.Guidance) :
    Regula.Shell.line { rule, subject := .moduleImport m imp, detail, guidance } =
      s!"{rule} {m} -> {imp}: {detail}" := by rfl

theorem guidanceLine_eq (f : Regula.Closed.Finding) :
    Regula.Shell.guidanceLine f = "fix: " ++ f.guidance.text := by rfl

theorem findingLines_eq (f : Regula.Closed.Finding) :
    Regula.Shell.findingLines f = [Regula.Shell.line f, Regula.Shell.guidanceLine f] := by rfl

theorem details_fail (first : Regula.Closed.Finding) (rest : List Regula.Closed.Finding) :
    Regula.Shell.details (.fail first rest) =
      (first :: rest).flatMap Regula.Shell.findingLines ++ [s!"{rest.length + 1} findings"] := by rfl

theorem detailText_append (a b : String) :
    detailText (a ++ b) = detailText a ++ detailText b := by
  simp [detailText, String.toList_append, List.flatMap_append, String.ofList_append]

theorem detailText_guidanceLine (f : Regula.Closed.Finding) :
    "  " ++ detailText (Regula.Shell.guidanceLine f) =
      "  fix: " ++ detailText f.guidance.text := by
  rw [guidanceLine_eq, detailText_append]
  have hp : detailText "fix: " = "fix: " := by decide
  rw [hp, ← String.append_assoc]
  rfl

theorem details_nil : Details (L := L) (E := E) [] := by
  simp [Details, printed]

theorem details_append {a b : List (Event L E)} (ha : Details a) (hb : Details b) : Details (a ++ b) := by
  refine ⟨fun e he => ?_, fun l hl => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact ha.1 e he
    · exact hb.1 e he
  · rw [printed_append] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ha.2 l hl
    · exact hb.2 l hl

theorem acted_of_saying {e : Event L E} (h : e.isOnlySaying = true) : e.acted? = none := by
  obtain ⟨o, r⟩ := e
  cases o <;> first | rfl | cases h

theorem say_spec {s : String} {t : List (Event L E)} {u : Unit} (h : Runs (say s : Prog L E Unit) t u) :
    Details t := by
  unfold say at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨rfl, -⟩ := runs_pure_iff.mp h₂
  refine ⟨fun e he => ?_, fun l hl => ?_⟩
  · simp only [List.append_nil, List.mem_singleton] at he
    subst he
    rfl
  · have hl' : l ∈ (("  " ++ detailText s).toList.splitOn '\n').map String.ofList := by
      simpa only [printed, Event.line?, List.append_nil, List.filterMap_cons, List.filterMap_nil,
        List.flatMap_cons, List.flatMap_nil, List.nil_append] using hl
    rw [detailText_lines] at hl'
    exact ⟨detailText s, List.mem_singleton.mp hl'⟩

theorem say_guidanceLine_spec {f : Regula.Closed.Finding} {t : List (Event L E)} {u : Unit}
    (h : Runs (say (Regula.Shell.guidanceLine f) : Prog L E Unit) t u) :
    printed t = ["  fix: " ++ detailText f.guidance.text] ∧ Details t := by
  have hd := say_spec h
  refine ⟨?_, hd⟩
  unfold say at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨rfl, -⟩ := runs_pure_iff.mp h₂
  simp only [printed, Event.line?, List.append_nil, List.filterMap_cons, List.filterMap_nil,
    List.flatMap_cons, List.flatMap_nil]
  rw [detailText_lines, detailText_guidanceLine]

theorem sayAll_spec {ls : List String} {t : List (Event L E)} {u : Unit}
    (h : Runs (sayAll ls : Prog L E Unit) t u) : Details t := by
  induction ls generalizing t with
  | nil =>
    rw [sayAll] at h
    obtain ⟨rfl, -⟩ := runs_pure_iff.mp h
    exact details_nil
  | cons l ls ih =>
    rw [sayAll] at h
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
    exact details_append (say_spec h₁) (ih h₂)

theorem finish_spec {text : String} {code c : UInt32} {t : List (Event L E)}
    (h : Runs (finish text code : Prog L E UInt32) t c) :
    c = code ∧ ∃ r, t = [⟨.println text, r⟩] := by
  unfold finish at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₂
  exact ⟨rfl, r, rfl⟩

theorem endsWith_of {pre : List (Event L E)} {line : String} {r : Resp (Op.println line : Op L E)}
    (hn : '\n' ∉ line.toList) (h : ∀ l ∈ printed pre, IsDetail l) :
    EndsWith (pre ++ [⟨.println line, r⟩]) line :=
  ⟨pre, r, rfl, hn, h⟩

theorem proofLine_no_break (v : Regula.Closed.Verdict) : '\n' ∉ v.proofLine.toList := by
  cases v <;> decide

set_option maxRecDepth 4096 in
theorem reportLabel_no_break (r : Report) : '\n' ∉ r.label.toList := by
  cases r with
  | full v => cases v <;> decide
  | refused | incomplete | proofOnly => decide

theorem proofLineOn_no_break (s : String) (v : Regula.Closed.Verdict) :
    '\n' ∉ (v.proofLineOn s).toList := by
  cases v with
  | pass =>
    have hs := (detailText_no_break s).1
    have hp := proofLine_no_break .pass
    simp only [Regula.Closed.Verdict.proofLineOn, String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hp, by decide⟩, hs⟩
  | fail | incomplete => exact proofLine_no_break _

theorem reportLabelOn_no_break (s : String) (r : Report) : '\n' ∉ (r.labelOn s).toList := by
  rcases r with (_ | _ | _) | _ | _ | _
  · have hs := (detailText_no_break s).1
    have hp := reportLabel_no_break (.full .pass)
    simp only [Report.labelOn, String.toList_append, List.mem_append, not_or]
    exact ⟨⟨hp, by decide⟩, hs⟩
  all_goals exact reportLabel_no_break _

theorem endsWith_serialized {t : List (Event L E)} {line : String} (h : EndsWith t line) :
    ∃ pre : List String, (serialized t).splitOn '\n' = pre.map String.toList ++ [line.toList, []] ∧
      ∀ l ∈ pre, IsDetail l := by
  obtain ⟨pre, r, rfl, hn, hd⟩ := h
  refine ⟨printed pre, ?_, hd⟩
  rw [serialized_split, printed_append]
  simp [printed, Event.line?, List.splitOn_eq_singleton hn, List.append_assoc]

theorem finishProof_spec {report : Regula.Closed.Report} {c : UInt32} {t : List (Event L E)}
    (h : Runs (finishProof report : Prog L E UInt32) t c) :
    c = report.verdict.exitCode ∧ EndsWith t report.verdict.proofLine ∧ ∀ e ∈ t, e.isOnlySaying = true := by
  unfold finishProof at h
  obtain ⟨t₁, t₂, u, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  have hd := sayAll_spec h₁
  obtain ⟨hc, r, rfl⟩ := finish_spec h₂
  refine ⟨hc, endsWith_of (proofLine_no_break _) hd.2, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hd.1 e he
  · have : e = _ := List.mem_singleton.mp he
    subst this
    rfl

theorem finishPlain_spec {subject : FilePath} {report : Regula.Closed.Report} {c : UInt32} {t : List (Event L E)}
    (h : Runs (finishPlain subject report : Prog L E UInt32) t c) :
    c = report.verdict.exitCode ∧ EndsWith t (report.verdict.proofLineOn subject.toString) ∧
      ∀ e ∈ t, e.isOnlySaying = true := by
  unfold finishPlain at h
  obtain ⟨t₁, t₂, u, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  have hd := sayAll_spec h₁
  obtain ⟨hc, r, rfl⟩ := finish_spec h₂
  refine ⟨hc, endsWith_of (proofLineOn_no_break _ _) hd.2, fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hd.1 e he
  · have : e = _ := List.mem_singleton.mp he
    subst this
    rfl

theorem finishShard_spec {shard : Regula.ShardReceipt.ShardSpec} {report : Regula.Closed.Report}
    {c : UInt32} {t : List (Event L E)}
    (h : Runs (finishShard shard report : Prog L E UInt32) t c) :
    c = report.verdict.exitCode ∧ EndsWith t (report.verdict.shardLine shard.index shard.count) ∧
      ∀ e ∈ t, e.isOnlySaying = true := by
  unfold finishShard at h
  obtain ⟨t₁, t₂, u, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  have hd := sayAll_spec h₁
  obtain ⟨hc, r, rfl⟩ := finish_spec h₂
  refine ⟨hc, endsWith_of (RegulaSpecification.ShardReceipt.shardLine_no_break shard.index shard.count _).1 hd.2,
    fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hd.1 e he
  · have : e = _ := List.mem_singleton.mp he
    subst this
    rfl

theorem finishShardOn_spec {shard : Regula.ShardReceipt.ShardSpec} {subject : FilePath}
    {report : Regula.Closed.Report} {c : UInt32} {t : List (Event L E)}
    (h : Runs (finishShardOn shard subject report : Prog L E UInt32) t c) :
    c = report.verdict.exitCode ∧ EndsWith t (report.verdict.shardLineOn shard.index shard.count subject.toString) ∧
      ∀ e ∈ t, e.isOnlySaying = true := by
  unfold finishShardOn at h
  obtain ⟨t₁, t₂, u, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  have hd := sayAll_spec h₁
  obtain ⟨hc, r, rfl⟩ := finish_spec h₂
  refine ⟨hc, endsWith_of (RegulaSpecification.ShardReceipt.shardLineOn_no_break shard.index shard.count _ _).1 hd.2,
    fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · exact hd.1 e he
  · have : e = _ := List.mem_singleton.mp he
    subst this
    rfl

theorem writeReceiptChecked_spec {receiptPath : FilePath} {text : String} {t : List (Event L E)}
    {b : Except String Unit}
    (h : Runs (writeReceiptChecked receiptPath text : Attempt L E Unit).run t b) :
    (b = .ok () ∧ ReceiptWriteOk receiptPath text t) ∨
    ((∃ why, b = .error why) ∧ ReceiptWriteFailed receiptPath text t) := by
  unfold writeReceiptChecked at h
  obtain ⟨t₁, t₂, rmeta, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  cases rmeta with
  | error e =>
    cases e with
    | noFileOrDirectory name code details =>
      dsimp only at h₂
      obtain ⟨t₃, t₄, rw_, rfl, h₃, h₄⟩ := runs_bind_iff.mp h₂
      obtain rfl := runs_call_iff.mp h₃
      have hallow : ReceiptMetaAllowed (.error (.noFileOrDirectory name code details)) :=
        .inl ⟨name, code, details, rfl⟩
      cases rw_ with
      | ok u =>
        cases u
        obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
        exact .inl ⟨rfl, _, hallow, rfl⟩
      | error e' =>
        obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
        exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, e', hallow, rfl⟩⟩
    | _ =>
      dsimp only at h₂
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      refine .inr ⟨⟨_, rfl⟩, .inl ⟨_, ?_, rfl⟩⟩
      rintro (⟨_, _, _, h1⟩ | ⟨_, h1, _⟩) <;> cases h1
  | ok meta_ =>
    dsimp only at h₂
    cases hft : meta_.type with
    | file =>
      simp only [hft] at h₂
      obtain ⟨t₃, t₄, rw_, rfl, h₃, h₄⟩ := runs_bind_iff.mp h₂
      obtain rfl := runs_call_iff.mp h₃
      have hallow : ReceiptMetaAllowed (.ok meta_) := .inr ⟨meta_, rfl, hft⟩
      cases rw_ with
      | ok u =>
        cases u
        obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
        exact .inl ⟨rfl, _, hallow, rfl⟩
      | error e' =>
        obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
        exact .inr ⟨⟨_, rfl⟩, .inr ⟨_, e', hallow, rfl⟩⟩
    | dir | symlink | other =>
      simp only [hft] at h₂
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      refine .inr ⟨⟨_, rfl⟩, .inl ⟨_, ?_, rfl⟩⟩
      rintro (⟨_, _, _, h1⟩ | ⟨_, h1, h2⟩)
      · cases h1
      · cases h1; rw [hft] at h2; cases h2

theorem not_failed_of_saying {e : Event L E} (h : e.isOnlySaying = true) : ¬ e.failed := by
  obtain ⟨o, r⟩ := e
  cases o <;> first | exact id | cases h

theorem requireEnv_spec {name why : String} {t : List (Event L E)} {b : Except String String}
    (h : Runs (requireEnv name why : Attempt L E String).run t b) :
    ∃ r, t = [⟨.getEnv name, r⟩] ∧ (∀ v, b = .ok v → r = some v) ∧ ((∃ e, b = .error e) → r = none) := by
  rw [requireEnv] at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  refine ⟨r, ?_⟩
  cases r with
  | some value =>
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₂
    exact ⟨rfl, fun v he => (by cases he; rfl), fun ⟨e, he⟩ => (by cases he)⟩
  | none =>
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₂
    exact ⟨rfl, fun v he => (by cases he), fun _ => rfl⟩

theorem loaded_spec {what : String} {r : Except String (Option (Root L) × List String)} :
    (∀ root, loaded what r = .ok root → ∃ log, r = .ok (some root, log)) ∧
      ∀ why, loaded what r = .error why →
        (∃ e, r = .error e) ∨ ∃ log, r = .ok (none, log) := by
  cases r with
  | error e => exact ⟨fun _ he => (by cases he), fun _ _ => .inl ⟨e, rfl⟩⟩
  | ok v =>
    obtain ⟨o, log⟩ := v
    cases o with
    | none => exact ⟨fun _ he => (by cases he), fun _ _ => .inr ⟨log, rfl⟩⟩
    | some root =>
      refine ⟨fun root' he => ?_, fun _ he => (by cases he)⟩
      cases he
      exact ⟨log, rfl⟩

theorem loadPlain_spec {T prior t : List (Event L E)} {p : Regula.Closed.Profile}
    {b : Except String (FilePath × Regula.Closed.Prepared)} (hT : t.Sublist T) (hq : Quiet prior)
    (h : Runs (loadPlain p : Attempt L E _).run t b) :
    Loaded PlainRoot PlainReason T p (b.map (·.2.input)) ∧
      (∀ d prep, b = .ok (d, prep) → prep.tables = prep.input.tables ∧
        ((⟨.realPath ".", .ok d⟩ : Event L E) ∈ T ∧
          ∃ sysroot root log, (⟨.loadWorkspace sysroot d, .ok (some root, log)⟩ : Event L E) ∈ T ∧ PlainRoot T root d) ∧ Clean t) ∧
      PlainPreparation (prior ++ t) := by
  unfold loadPlain at h
  obtain ⟨t₁, t₂, r₁, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
  obtain ⟨e₁, rfl, v1, v2⟩ := requireEnv_spec h₁
  have hT' : (([⟨.getEnv "LEAN_SYSROOT", e₁⟩] : List (Event L E)) ++ t₂).Sublist T := hT
  have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT'
  have hmem₁ : (⟨.getEnv "LEAN_SYSROOT", e₁⟩ : Event L E) ∈ T := hT'.subset (by simp)
  cases r₁ with
  | error why =>
    obtain ⟨rfl, rfl⟩ := h₂
    have he : e₁ = none := v2 ⟨why, rfl⟩
    subst he
    exact ⟨.inr ⟨.noSysroot hmem₁, why, rfl⟩, (fun _ _ he => by cases he),
      .inl (by simpa using hq.append (quiet_one (o := .getEnv "LEAN_SYSROOT") (r := none) trivial))⟩
  | ok sysroot =>
    have he : e₁ = some sysroot := v1 sysroot rfl
    subst he
    obtain ⟨t₃, t₄, r₃, rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₂
    obtain ⟨r₅, h₅, rfl⟩ := runs_attempt_iff.mp h₃
    obtain rfl := runs_call_iff.mp h₅
    have hT₄ : t₄.Sublist T := (List.sublist_append_right _ _).trans hT₂
    cases r₅ with
    | error e =>
      obtain ⟨rfl, rfl⟩ := h₄
      exact ⟨.inr ⟨.noDirectory (e := e) (hT₂.subset (by simp)), _, rfl⟩, (fun _ _ he => by cases he),
        .inl (by simpa using hq.append (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .error e⟩] : List (Event L E))))⟩
    | ok dir =>
      obtain ⟨t₅, t₆, r₆, rfl, h₆, h₇⟩ := runs_attempt_bind_iff.mp h₄
      obtain ⟨t₇, t₈, r₈, rfl, h₈, h₉⟩ := runs_bind_iff.mp h₆
      obtain rfl := runs_call_iff.mp h₈
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₉
      have hT₆ : t₆.Sublist T := (List.sublist_append_right _ _).trans hT₄
      have hmemLoad : (⟨.loadWorkspace sysroot dir, r₈⟩ : Event L E) ∈ T := hT₄.subset (by simp)
      have hpre : Quiet (prior ++ [⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .ok dir⟩]) :=
        hq.append (by quiet_events)
      obtain ⟨l1, l2⟩ := loaded_spec (what := "the workspace") (r := r₈)
      cases hl : loaded "the workspace" r₈ with
      | error why =>
        rw [hl] at h₇
        obtain ⟨rfl, rfl⟩ := h₇
        refine ⟨.inr ⟨.load hmem₁ (hT₂.subset (by simp)) hmemLoad (l2 why hl), why, rfl⟩, (fun _ _ he => by cases he), ?_⟩
        rcases l2 why hl with ⟨e, rfl⟩ | ⟨log, rfl⟩
        · exact .inr ⟨_, sysroot, dir, .error e, [], by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, quiet_nil⟩
        · exact .inr ⟨_, sysroot, dir, .ok (none, log), [], by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, quiet_nil⟩
      | ok root =>
        rw [hl] at h₇
        obtain ⟨log, rfl⟩ := l1 root hl
        have hprep {u : List (Event L E)} (hu : InputPreparation root u) : PlainPreparation (prior ++ ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] ++
            ([⟨.realPath ".", .ok dir⟩] ++ ([⟨.loadWorkspace sysroot dir, .ok (some root, log)⟩] ++ u)))) :=
          .inr ⟨_, sysroot, dir, .ok (some root, log), u, by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, hu⟩
        obtain ⟨t₁₁, t₁₂, r₁₂, rfl, h₁₃, h₁₄⟩ := runs_attempt_bind_iff.mp h₇
        obtain ⟨e₂, rfl, w1, w2⟩ := requireEnv_spec h₁₃
        have hmemEnv : (⟨.getEnv "LEAN_PATH", e₂⟩ : Event L E) ∈ T := hT₆.subset (by simp)
        have hT₁₂ : t₁₂.Sublist T := (List.sublist_append_right _ _).trans hT₆
        have hqe : Quiet ([⟨.getEnv "LEAN_PATH", e₂⟩] : List (Event L E)) := quiet_one trivial
        cases r₁₂ with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₁₄
          have he : e₂ = none := w2 ⟨why, rfl⟩
          subst he
          exact ⟨.inr ⟨.noSearchPath hmemEnv, why, rfl⟩, (fun _ _ he => by cases he),
            by simpa using hprep (u := [⟨.getEnv "LEAN_PATH", none⟩]) (InputPreparation.prepend (t := []) hqe (fun e he => by cases he))⟩
        | ok received =>
          have he : e₂ = some received := w1 received rfl
          subst he
          dsimp only at h₁₄
          split at h₁₄
          · rename_i hdis
            obtain ⟨tI, tP, rI, rfl, hI, hP⟩ := runs_attempt_bind_iff.mp h₁₄
            obtain ⟨o1, otab, o2⟩ := inputOf_spec ((List.sublist_append_left _ _).trans hT₁₂) hI
            have hroot : PlainRoot T root dir := ⟨sysroot, log, received, hmem₁, hmemLoad,
              hT₂.subset (by simp), hmemEnv, (startsSearchPath_eq_true_iff _ _).mp (by simpa using hdis)⟩
            have hend : tP = [] ∧ b.map (·.2.input) = rI.map (·.input) ∧ ∀ d prep, b = .ok (d, prep) → d = dir ∧ rI = .ok prep := by
              cases rI with
              | error why => obtain ⟨rfl, rfl⟩ := hP; exact ⟨rfl, rfl, fun _ _ he => by cases he⟩
              | ok prep =>
                obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp hP
                exact ⟨rfl, rfl, fun d prep' he => by cases he; exact ⟨rfl, rfl⟩⟩
            obtain ⟨rfl, hmap, hsub⟩ := hend
            refine ⟨?_, fun d prep he => ?_, by simpa [List.append_assoc] using hprep (u := [⟨.getEnv "LEAN_PATH", some received⟩] ++ tI) (o2.prepend hqe)⟩
            · rw [hmap]
              rcases o1 with ⟨f, roots, allow, hb, he, -⟩ | ⟨hf, why, rfl⟩
              · exact .inl ⟨root, dir, f, roots, allow, hroot, hb, he⟩
              · exact .inr ⟨.build hroot hf, why, rfl⟩
            · obtain ⟨rfl, hi⟩ := hsub d prep he
              refine ⟨otab prep hi, ⟨hT₂.subset (by simp), sysroot, root, log, hmemLoad, hroot⟩, ?_⟩
              rcases o1 with ⟨f, roots, allow, -, -, hcl⟩ | ⟨-, why, hw⟩
              · have hc₁ : Clean ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .ok d⟩,
                    ⟨.loadWorkspace sysroot d, .ok (some root, log)⟩, ⟨.getEnv "LEAN_PATH", some received⟩] : List (Event L E)) := by
                  intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact fun hn => by cases hn
                  · rintro ⟨y, hy⟩; cases hy
                  · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> cases hy
                  · exact fun hn => by cases hn
                simpa [List.append_assoc] using hc₁.append (hcl prep hi)
              · rw [hw] at hi; cases hi
          · rename_i hd
            obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₁₄
            exact ⟨.inr ⟨.otherSearchPath hmem₁ (hT₂.subset (by simp)) hmemLoad hmemEnv ((startsSearchPath_eq_false_iff _ _).mp (by simpa using hd)), _, rfl⟩,
              (fun _ _ he => by cases he),
              by simpa using hprep (u := [⟨.getEnv "LEAN_PATH", some received⟩]) (InputPreparation.prepend (t := []) hqe (fun e he => by cases he))⟩

theorem loadTree_spec {T t : List (Event L E)} {sysroot : String} {projectDir tree : FilePath}
    {p : Regula.Closed.Profile} {b : Except String Regula.Closed.Prepared} (hT : t.Sublist T)
    (h : Runs (loadTree sysroot projectDir tree p : Attempt L E _).run t b) :
    Loaded (TreeRoot sysroot projectDir tree) (TreeReason sysroot projectDir tree) T p (b.map (·.input)) ∧
      (∀ prep, b = .ok prep → prep.tables = prep.input.tables ∧ Clean t) ∧ RulesPreparation sysroot tree t := by
  unfold loadTree at h
  obtain ⟨t₃, t₄, r₃, rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h
  obtain ⟨r₅, h₅, rfl⟩ := runs_attempt_iff.mp h₃
  obtain rfl := runs_call_iff.mp h₅
  have hT₄ : t₄.Sublist T := (List.sublist_append_right _ _).trans hT
  cases r₅ with
  | error e =>
    obtain ⟨rfl, rfl⟩ := h₄
    exact ⟨.inr ⟨.noTree (e := e) (hT.subset (by simp)), _, rfl⟩, fun _ he => (by cases he),
      .inl (by simpa using quiet_one (o := .realPath tree) (r := .error e) trivial)⟩
  | ok dir =>
    obtain ⟨t₅, t₆, r₆, rfl, h₆, h₇⟩ := runs_attempt_bind_iff.mp h₄
    obtain ⟨t₇, t₈, r₈, rfl, h₈, h₉⟩ := runs_bind_iff.mp h₆
    obtain rfl := runs_call_iff.mp h₈
    obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₉
    have hT₆ : t₆.Sublist T := (List.sublist_append_right _ _).trans hT₄
    have hmemLoad : (⟨.loadRoot sysroot dir, r₈⟩ : Event L E) ∈ T := hT₄.subset (by simp)
    have hpre : Quiet ([⟨.realPath tree, .ok dir⟩] : List (Event L E)) := quiet_one trivial
    obtain ⟨l1, l2⟩ := loaded_spec (what := "the configuration") (r := r₈)
    cases hl : loaded "the configuration" r₈ with
    | error why =>
      rw [hl] at h₇
      obtain ⟨rfl, rfl⟩ := h₇
      refine ⟨.inr ⟨.load (hT.subset (by simp)) hmemLoad (l2 why hl), why, rfl⟩, fun _ he => (by cases he), ?_⟩
      rcases l2 why hl with ⟨e, rfl⟩ | ⟨log, rfl⟩
      · exact .inr ⟨_, dir, .error e, [], by simp, hpre, by simp, quiet_nil⟩
      · exact .inr ⟨_, dir, .ok (none, log), [], by simp, hpre, by simp, quiet_nil⟩
    | ok root =>
      rw [hl] at h₇
      obtain ⟨log, rfl⟩ := l1 root hl
      obtain ⟨t₉, t₁₀, r₉, rfl, h₁₀, h₁₁⟩ := runs_attempt_bind_iff.mp h₇
      obtain ⟨r₁₀, h₁₂, rfl⟩ := runs_attempt_iff.mp h₁₀
      obtain rfl := runs_call_iff.mp h₁₂
      have hT₁₀ : t₁₀.Sublist T := (List.sublist_append_right _ _).trans hT₆
      have hqp : Quiet ([⟨.realPath projectDir, r₁₀⟩] : List (Event L E)) := quiet_one trivial
      cases r₁₀ with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₁₁
        exact ⟨.inr ⟨.noProject (hT.subset (by simp)) hmemLoad
            (hT₆.subset (List.mem_append_left _ (List.mem_singleton.mpr rfl))), _, rfl⟩,
          fun _ he => (by cases he),
          .inr ⟨_, dir, .ok (some root, log), [⟨.realPath projectDir, .error e⟩], by simp, hpre, by simp,
            InputPreparation.prepend (t := []) hqp (fun _ he => by cases he)⟩⟩
      | ok project =>
        obtain ⟨o1, otab, o2⟩ := inputOf_spec hT₁₀ h₁₁
        refine ⟨?_, fun prep he => ⟨otab prep he, ?_⟩,
          .inr ⟨_, dir, .ok (some root, log), [⟨.realPath projectDir, .ok project⟩] ++ t₁₀, by simp, hpre, by simp,
            o2.prepend hqp⟩⟩
        · have hroot : TreeRoot sysroot projectDir tree T root project :=
            ⟨dir, log, hT.subset (by simp), hmemLoad, hT₆.subset (by simp)⟩
          rcases o1 with ⟨f, roots, allow, hb, he, -⟩ | ⟨hf, why, rfl⟩
          · exact .inl ⟨root, project, f, roots, allow, hroot, hb, he⟩
          · exact .inr ⟨.build hroot hf, why, rfl⟩
        · subst he
          rcases o1 with ⟨f, roots, allow, -, -, hcl⟩ | ⟨-, why, hw⟩
          · have hc₁ : Clean ([⟨.realPath tree, .ok dir⟩, ⟨.loadRoot sysroot dir, .ok (some root, log)⟩,
                ⟨.realPath projectDir, .ok project⟩] : List (Event L E)) := by
              intro x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · rintro ⟨y, hy⟩; cases hy
              · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> cases hy
              · rintro ⟨y, hy⟩; cases hy
            simpa [List.append_assoc] using hc₁.append (hcl prep rfl)
          · cases hw

theorem loadProof_spec {T t : List (Event L E)} {target : FilePath} {p : Regula.Closed.Profile}
    {b : Except String (FilePath × Regula.Closed.Prepared)} (hT : t.Sublist T)
    (h : Runs (loadProof target p : Attempt L E _).run t b) :
    Loaded (OutProofRoot target) (OutProofReason target) T p (b.map (·.2.input)) ∧
      (∀ d prep, b = .ok (d, prep) → prep.tables = prep.input.tables ∧
        ((⟨.realPath target, .ok d⟩ : Event L E) ∈ T ∧
          ∃ sysroot root log err name code details,
            SysrootIs T sysroot ∧
            (⟨.symlinkMetadata (d / "lakefile.lean"), .error err⟩ : Event L E) ∈ T ∧
            err = .noFileOrDirectory name code details ∧
            (⟨.loadRoot sysroot d, .ok (some root, log)⟩ : Event L E) ∈ T ∧ OutProofRoot target T root d) ∧ Clean t) ∧
      OutProofPreparation target t := by
  unfold loadProof at h
  by_cases hempty : target.toString.isEmpty = true
  · rw [ite_eq_left (by simp [hempty])] at h
    obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h
    exact ⟨.inr ⟨.emptyTarget (String.isEmpty_iff.mp hempty), _, rfl⟩,
      (fun _ _ he => by cases he), .inl quiet_nil⟩
  · have hne : target.toString ≠ "" := fun he => hempty (by simp [he])
    rw [ite_eq_right (by simp [hempty])] at h
    obtain ⟨t₁, t₂, r₁, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
    obtain ⟨e₁, rfl, v1, v2⟩ := requireEnv_spec h₁
    have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT
    have hmem₁ : (⟨.getEnv "LEAN_SYSROOT", e₁⟩ : Event L E) ∈ T := hT.subset (by simp)
    cases r₁ with
    | error why =>
      obtain ⟨rfl, rfl⟩ := h₂
      have he : e₁ = none := v2 ⟨why, rfl⟩
      subst he
      exact ⟨.inr ⟨.noSysroot hmem₁, why, rfl⟩, (fun _ _ he => by cases he),
        .inl (by simpa using quiet_one (o := .getEnv "LEAN_SYSROOT") (r := none) trivial)⟩
    | ok sysroot =>
      have he : e₁ = some sysroot := v1 sysroot rfl
      subst he
      obtain ⟨t₃, t₄, r₃, rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨r₅, h₅, rfl⟩ := runs_attempt_iff.mp h₃
      obtain rfl := runs_call_iff.mp h₅
      have hT₄ : t₄.Sublist T := (List.sublist_append_right _ _).trans hT₂
      cases r₅ with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₄
        exact ⟨.inr ⟨.noDirectory (e := e) hne (hT₂.subset (by simp)), _, rfl⟩, (fun _ _ he => by cases he),
          .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .error e⟩] : List (Event L E))))⟩
      | ok dir =>
        have hmemDir : (⟨.realPath target, .ok dir⟩ : Event L E) ∈ T := hT₂.subset (by simp)
        obtain ⟨t₅, t₆, r₅', rfl, h₅', h₆⟩ := runs_attempt_bind_iff.mp h₄
        obtain ⟨rmeta, rfl, n1, n2, n3⟩ := existsByName_spec h₅'
        have hT₆ : t₆.Sublist T := (List.sublist_append_right _ _).trans hT₄
        have hmemMeta : (⟨.symlinkMetadata (dir / "lakefile.lean"), rmeta⟩ : Event L E) ∈ T := hT₄.subset (by simp)
        cases r₅' with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₆
          exact ⟨.inr ⟨.leanConfig hne hmemDir hmemMeta (n3 ⟨why, rfl⟩), why, rfl⟩,
            (fun _ _ he => by cases he),
            .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
              ⟨.symlinkMetadata (dir / "lakefile.lean"), rmeta⟩] : List (Event L E))))⟩
        | ok shadowed =>
          cases shadowed with
          | true =>
            obtain ⟨metadata, rfl⟩ := n1 rfl
            dsimp only at h₆
            obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₆
            exact ⟨.inr ⟨.configShadowed hne hmemDir hmemMeta, _, rfl⟩, (fun _ _ he => by cases he),
              .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
                ⟨.symlinkMetadata (dir / "lakefile.lean"), .ok metadata⟩] : List (Event L E))))⟩
          | false =>
            obtain ⟨err, rfl, name, code, details, rfl⟩ := n2 rfl
            dsimp only at h₆
            obtain ⟨t₇, t₈, r₆, rfl, h₇, h₈⟩ := runs_attempt_bind_iff.mp h₆
            obtain ⟨t₉, t₁₀, r₉, rfl, h₉, h₁₀⟩ := runs_bind_iff.mp h₇
            obtain rfl := runs_call_iff.mp h₉
            obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₁₀
            have hT₈ : t₈.Sublist T := (List.sublist_append_right _ _).trans hT₆
            have hmemLoad : (⟨.loadRoot sysroot dir, r₉⟩ : Event L E) ∈ T := hT₆.subset (by simp)
            have hpre : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
                ⟨.symlinkMetadata (dir / "lakefile.lean"), .error (.noFileOrDirectory name code details)⟩] : List (Event L E)) := by
              quiet_events
            obtain ⟨l1, l2⟩ := loaded_spec (what := "the configuration") (r := r₉)
            cases hl : loaded "the configuration" r₉ with
            | error why =>
              rw [hl] at h₈
              obtain ⟨rfl, rfl⟩ := h₈
              refine ⟨.inr ⟨.load hne hmem₁ hmemDir hmemMeta rfl hmemLoad (l2 why hl), why, rfl⟩, (fun _ _ he => by cases he), ?_⟩
              rcases l2 why hl with ⟨e, rfl⟩ | ⟨log, rfl⟩
              · exact .inr ⟨_, sysroot, dir, _, name, code, details, .error e, [], by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, quiet_nil⟩
              · exact .inr ⟨_, sysroot, dir, _, name, code, details, .ok (none, log), [], by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, quiet_nil⟩
            | ok root =>
              rw [hl] at h₈
              dsimp only at h₈
              obtain ⟨log, rfl⟩ := l1 root hl
              have hloaded : OutProofLoaded target T root dir :=
                ⟨hne, sysroot, _, name, code, details, log, hmem₁, hmemDir, hmemMeta, rfl, hmemLoad⟩
              by_cases hdt : root.defaultTargets.isEmpty = true
              · rw [ite_eq_left hdt] at h₈
                obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₈
                have hnil : root.defaultTargets = [] := List.isEmpty_iff.mp hdt
                refine ⟨.inr ⟨.emptyTargets hloaded hnil, _, rfl⟩, (fun _ _ he => by cases he),
                  .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), [],
                    by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, ?_⟩⟩
                dsimp only
                rw [ite_eq_right (by simp [hnil])]
                exact quiet_nil
              · rw [ite_eq_right hdt] at h₈
                have hdt_ne : root.defaultTargets ≠ [] := fun he => hdt (by simp [he])
                cases hfind : root.defaultTargets.find? (fun t => (root.findLib t).isNone) with
                | some bad =>
                  rw [hfind] at h₈
                  dsimp only at h₈
                  obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₈
                  obtain ⟨hnone, as, bs, hdt_eq, -⟩ := List.find?_eq_some_iff_append.mp hfind
                  have hmem_bad : bad ∈ root.defaultTargets := hdt_eq ▸ by simp
                  have hfl_none : root.findLib bad = none := Option.isNone_iff_eq_none.mp hnone
                  refine ⟨.inr ⟨.notLibrary hloaded hmem_bad hfl_none, _, rfl⟩, (fun _ _ he => by cases he),
                    .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), [],
                      by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, ?_⟩⟩
                  dsimp only
                  rw [ite_eq_right (fun ⟨_, hall⟩ => by have := hall bad hmem_bad; simp [hfl_none] at this)]
                  exact quiet_nil
                | none =>
                  rw [hfind] at h₈
                  dsimp only at h₈
                  have hall_lib : ∀ tgt ∈ root.defaultTargets, (root.findLib tgt).isSome = true := by
                    intro tgt htgt
                    have hn := List.find?_eq_none.mp hfind tgt htgt
                    cases hlib : root.findLib tgt <;> simp_all
                  obtain ⟨tI, tP, rI, rfl, hI, hP⟩ := runs_attempt_bind_iff.mp h₈
                  obtain ⟨o1, otab, o2⟩ := inputOf_spec ((List.sublist_append_left _ _).trans hT₈) hI
                  have hroot : OutProofRoot target T root dir := ⟨hloaded, hdt_ne, hall_lib⟩
                  have hend : tP = [] ∧ b.map (·.2.input) = rI.map (·.input) ∧
                      ∀ d prep, b = .ok (d, prep) → d = dir ∧ rI = .ok prep := by
                    cases rI with
                    | error why => obtain ⟨rfl, rfl⟩ := hP; exact ⟨rfl, rfl, fun _ _ he => by cases he⟩
                    | ok prep =>
                      obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp hP
                      exact ⟨rfl, rfl, fun d prep' he => by cases he; exact ⟨rfl, rfl⟩⟩
                  obtain ⟨rfl, hmap, hsub⟩ := hend
                  refine ⟨?_, fun d prep he => ?_,
                    .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), tI,
                      by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl,
                      by dsimp only; rw [ite_eq_left ⟨hdt_ne, hall_lib⟩]; exact o2⟩⟩
                  · rw [hmap]
                    rcases o1 with ⟨f, roots, allow, hb, he', -⟩ | ⟨hf, why, rfl⟩
                    · exact .inl ⟨root, dir, f, roots, allow, hroot, hb, he'⟩
                    · exact .inr ⟨.build hroot hf, why, rfl⟩
                  · obtain ⟨rfl, hi⟩ := hsub d prep he
                    refine ⟨otab prep hi, ⟨hmemDir, sysroot, root, log, _, name, code, details,
                      hmem₁, hmemMeta, rfl, hmemLoad, hroot⟩, ?_⟩
                    rcases o1 with ⟨f, roots, allow, -, -, hcl⟩ | ⟨-, why, hw⟩
                    · have hc₁ : Clean ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok d⟩,
                          ⟨.symlinkMetadata (d / "lakefile.lean"), .error (.noFileOrDirectory name code details)⟩,
                          ⟨.loadRoot sysroot d, .ok (some root, log)⟩] : List (Event L E)) := by
                        intro x hx
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl
                        · exact fun hn => by cases hn
                        · rintro ⟨y, hy⟩; cases hy
                        · rintro ⟨e, he, hn⟩; cases he; exact hn _ _ _ rfl
                        · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> cases hy
                      simpa [List.append_assoc] using hc₁.append (hcl prep hi)
                    · rw [hw] at hi; cases hi

theorem loadPlainShard_spec {T prior t : List (Event L E)} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec}
    {b : Except String (FilePath × Regula.Closed.Prepared × Std.HashMap Name Lean.ConstantInfo × Regula.ReplayPartition.ReplayPlan)}
    (hT : t.Sublist T) (hq : Quiet prior)
    (h : Runs (loadPlainShard p shard : Attempt L E _).run t b) :
    LoadedShard PlainRoot PlainReason shard T p (b.map (·.2.1.input)) ∧
      (∀ d prep rc plan, b = .ok (d, prep, rc, plan) → prep.tables = prep.input.tables ∧
        (∃ root f roots allow, PlainRoot T root d ∧
          ((⟨.realPath ".", .ok d⟩ : Event L E) ∈ T ∧
            ∃ sysroot log, (⟨.loadWorkspace sysroot d, .ok (some root, log)⟩ : Event L E) ∈ T) ∧
          BuildRead T root d f roots allow ∧
          rc = f.replayConstants prep.input ∧
          f.input roots p allow = .ok prep.input ∧
          Regula.ReplayPartition.buildPlan (f.replayConstants prep.input) = .ok plan ∧
          (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ T) ∧ Clean t) ∧
      PlainPreparation (prior ++ t) := by
  unfold loadPlainShard at h
  obtain ⟨t₁, t₂, r₁, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
  obtain ⟨e₁, rfl, v1, v2⟩ := requireEnv_spec h₁
  have hT' : (([⟨.getEnv "LEAN_SYSROOT", e₁⟩] : List (Event L E)) ++ t₂).Sublist T := hT
  have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT'
  have hmem₁ : (⟨.getEnv "LEAN_SYSROOT", e₁⟩ : Event L E) ∈ T := hT'.subset (by simp)
  cases r₁ with
  | error why =>
    obtain ⟨rfl, rfl⟩ := h₂
    have he : e₁ = none := v2 ⟨why, rfl⟩
    subst he
    exact ⟨.inr ⟨.noSysroot hmem₁, why, rfl⟩, (fun _ _ _ _ he => by cases he),
      .inl (by simpa using hq.append (quiet_one (o := .getEnv "LEAN_SYSROOT") (r := none) trivial))⟩
  | ok sysroot =>
    have he : e₁ = some sysroot := v1 sysroot rfl
    subst he
    obtain ⟨t₃, t₄, r₃, rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₂
    obtain ⟨r₅, h₅, rfl⟩ := runs_attempt_iff.mp h₃
    obtain rfl := runs_call_iff.mp h₅
    have hT₄ : t₄.Sublist T := (List.sublist_append_right _ _).trans hT₂
    cases r₅ with
    | error e =>
      obtain ⟨rfl, rfl⟩ := h₄
      exact ⟨.inr ⟨.noDirectory (e := e) (hT₂.subset (by simp)), _, rfl⟩, (fun _ _ _ _ he => by cases he),
        .inl (by simpa using hq.append (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .error e⟩] : List (Event L E))))⟩
    | ok dir =>
      obtain ⟨t₅, t₆, r₆, rfl, h₆, h₇⟩ := runs_attempt_bind_iff.mp h₄
      obtain ⟨t₇, t₈, r₈, rfl, h₈, h₉⟩ := runs_bind_iff.mp h₆
      obtain rfl := runs_call_iff.mp h₈
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₉
      have hT₆ : t₆.Sublist T := (List.sublist_append_right _ _).trans hT₄
      have hmemLoad : (⟨.loadWorkspace sysroot dir, r₈⟩ : Event L E) ∈ T := hT₄.subset (by simp)
      have hpre : Quiet (prior ++ [⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .ok dir⟩]) :=
        hq.append (by quiet_events)
      obtain ⟨l1, l2⟩ := loaded_spec (what := "the workspace") (r := r₈)
      cases hl : loaded "the workspace" r₈ with
      | error why =>
        rw [hl] at h₇
        obtain ⟨rfl, rfl⟩ := h₇
        refine ⟨.inr ⟨.load hmem₁ (hT₂.subset (by simp)) hmemLoad (l2 why hl), why, rfl⟩, (fun _ _ _ _ he => by cases he), ?_⟩
        rcases l2 why hl with ⟨e, rfl⟩ | ⟨log, rfl⟩
        · exact .inr ⟨_, sysroot, dir, .error e, [], by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, quiet_nil⟩
        · exact .inr ⟨_, sysroot, dir, .ok (none, log), [], by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, quiet_nil⟩
      | ok root =>
        rw [hl] at h₇
        obtain ⟨log, rfl⟩ := l1 root hl
        have hprep {u : List (Event L E)} (hu : InputPreparation root u) : PlainPreparation (prior ++ ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] ++
            ([⟨.realPath ".", .ok dir⟩] ++ ([⟨.loadWorkspace sysroot dir, .ok (some root, log)⟩] ++ u)))) :=
          .inr ⟨_, sysroot, dir, .ok (some root, log), u, by simp [List.append_assoc], hpre, by simp [SysrootIs], by simp, hu⟩
        obtain ⟨t₁₁, t₁₂, r₁₂, rfl, h₁₃, h₁₄⟩ := runs_attempt_bind_iff.mp h₇
        obtain ⟨e₂, rfl, w1, w2⟩ := requireEnv_spec h₁₃
        have hmemEnv : (⟨.getEnv "LEAN_PATH", e₂⟩ : Event L E) ∈ T := hT₆.subset (by simp)
        have hT₁₂ : t₁₂.Sublist T := (List.sublist_append_right _ _).trans hT₆
        have hqe : Quiet ([⟨.getEnv "LEAN_PATH", e₂⟩] : List (Event L E)) := quiet_one trivial
        cases r₁₂ with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₁₄
          have he : e₂ = none := w2 ⟨why, rfl⟩
          subst he
          exact ⟨.inr ⟨.noSearchPath hmemEnv, why, rfl⟩, (fun _ _ _ _ he => by cases he),
            by simpa using hprep (u := [⟨.getEnv "LEAN_PATH", none⟩]) (InputPreparation.prepend (t := []) hqe (fun e he => by cases he))⟩
        | ok received =>
          have he : e₂ = some received := w1 received rfl
          subst he
          dsimp only at h₁₄
          split at h₁₄
          · rename_i hdis
            obtain ⟨tI, tP, rI, rfl, hI, hP⟩ := runs_attempt_bind_iff.mp h₁₄
            obtain ⟨o1, otab, o2⟩ := inputOfShard_spec ((List.sublist_append_left _ _).trans hT₁₂) hI
            have hroot : PlainRoot T root dir := ⟨sysroot, log, received, hmem₁, hmemLoad,
              hT₂.subset (by simp), hmemEnv, (startsSearchPath_eq_true_iff _ _).mp (by simpa using hdis)⟩
            have hend : tP = [] ∧ b.map (·.2.1.input) = rI.map (·.1.input) ∧
                ∀ d prep rc plan, b = .ok (d, prep, rc, plan) → d = dir ∧ rI = .ok (prep, rc, plan) := by
              cases rI with
              | error why => obtain ⟨rfl, rfl⟩ := hP; exact ⟨rfl, rfl, fun _ _ _ _ he => by cases he⟩
              | ok triple =>
                obtain ⟨prep, rc, plan⟩ := triple
                obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp hP
                exact ⟨rfl, rfl, fun d prep' rc' plan' he => by cases he; exact ⟨rfl, rfl⟩⟩
            obtain ⟨rfl, hmap, hsub⟩ := hend
            refine ⟨?_, fun d prep rc plan he => ?_,
              by simpa [List.append_assoc] using hprep (u := [⟨.getEnv "LEAN_PATH", some received⟩] ++ tI) (o2.prepend hqe)⟩
            · rw [hmap]
              rcases o1 with ⟨f, roots, allow, hb, he', -⟩ | ⟨hf, why, rfl⟩
              · exact .inl ⟨root, dir, f, roots, allow, hroot, hb, he'⟩
              · exact .inr ⟨.build hroot hf, why, rfl⟩
            · obtain ⟨rfl, hi⟩ := hsub d prep rc plan he
              rcases o1 with ⟨f', roots, allow, hb, -, hcl⟩ | ⟨-, why, hw⟩
              · obtain ⟨hrc, hinp, hplan, hmemR, hclI⟩ := hcl prep rc plan hi
                have hc₁ : Clean ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath ".", .ok d⟩,
                      ⟨.loadWorkspace sysroot d, .ok (some root, log)⟩, ⟨.getEnv "LEAN_PATH", some received⟩] : List (Event L E)) := by
                  intro x hx
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact fun hn => by cases hn
                  · rintro ⟨y, hy⟩; cases hy
                  · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> cases hy
                  · exact fun hn => by cases hn
                exact ⟨otab prep rc plan hi,
                  ⟨root, f', roots, allow, hroot, ⟨hT₂.subset (by simp), sysroot, log, hmemLoad⟩, hb, hrc, hinp, hplan, hmemR⟩,
                  by simpa [List.append_assoc] using hc₁.append hclI⟩
              · rw [hw] at hi; cases hi
          · rename_i hd
            obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₁₄
            exact ⟨.inr ⟨.otherSearchPath hmem₁ (hT₂.subset (by simp)) hmemLoad hmemEnv
              ((startsSearchPath_eq_false_iff _ _).mp (by simpa using hd)), _, rfl⟩,
              (fun _ _ _ _ he => by cases he),
              by simpa using hprep (u := [⟨.getEnv "LEAN_PATH", some received⟩]) (InputPreparation.prepend (t := []) hqe (fun e he => by cases he))⟩

theorem loadProofShard_spec {T t : List (Event L E)} {target : FilePath} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec}
    {b : Except String (FilePath × Regula.Closed.Prepared × Std.HashMap Name Lean.ConstantInfo × Regula.ReplayPartition.ReplayPlan)}
    (hT : t.Sublist T)
    (h : Runs (loadProofShard target p shard : Attempt L E _).run t b) :
    LoadedShard (OutProofRoot target) (OutProofReason target) shard T p (b.map (·.2.1.input)) ∧
      (∀ d prep rc plan, b = .ok (d, prep, rc, plan) → prep.tables = prep.input.tables ∧
        (∃ root f roots allow, OutProofRoot target T root d ∧
          ((⟨.realPath target, .ok d⟩ : Event L E) ∈ T ∧
            ∃ sysroot log err name code details,
              SysrootIs T sysroot ∧
              (⟨.symlinkMetadata (d / "lakefile.lean"), .error err⟩ : Event L E) ∈ T ∧
              err = .noFileOrDirectory name code details ∧
              (⟨.loadRoot sysroot d, .ok (some root, log)⟩ : Event L E) ∈ T) ∧
          BuildRead T root d f roots allow ∧
          rc = f.replayConstants prep.input ∧
          f.input roots p allow = .ok prep.input ∧
          Regula.ReplayPartition.buildPlan (f.replayConstants prep.input) = .ok plan ∧
          (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ T) ∧ Clean t) ∧
      OutProofPreparation target t := by
  unfold loadProofShard at h
  by_cases hempty : target.toString.isEmpty = true
  · rw [ite_eq_left (by simp [hempty])] at h
    obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h
    exact ⟨.inr ⟨.emptyTarget (String.isEmpty_iff.mp hempty), _, rfl⟩,
      (fun _ _ _ _ he => by cases he), .inl quiet_nil⟩
  · have hne : target.toString ≠ "" := fun he => hempty (by simp [he])
    rw [ite_eq_right (by simp [hempty])] at h
    obtain ⟨t₁, t₂, r₁, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
    obtain ⟨e₁, rfl, v1, v2⟩ := requireEnv_spec h₁
    have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT
    have hmem₁ : (⟨.getEnv "LEAN_SYSROOT", e₁⟩ : Event L E) ∈ T := hT.subset (by simp)
    cases r₁ with
    | error why =>
      obtain ⟨rfl, rfl⟩ := h₂
      have he : e₁ = none := v2 ⟨why, rfl⟩
      subst he
      exact ⟨.inr ⟨.noSysroot hmem₁, why, rfl⟩, (fun _ _ _ _ he => by cases he),
        .inl (by simpa using quiet_one (o := .getEnv "LEAN_SYSROOT") (r := none) trivial)⟩
    | ok sysroot =>
      have he : e₁ = some sysroot := v1 sysroot rfl
      subst he
      obtain ⟨t₃, t₄, r₃, rfl, h₃, h₄⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨r₅, h₅, rfl⟩ := runs_attempt_iff.mp h₃
      obtain rfl := runs_call_iff.mp h₅
      have hT₄ : t₄.Sublist T := (List.sublist_append_right _ _).trans hT₂
      cases r₅ with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₄
        exact ⟨.inr ⟨.noDirectory (e := e) hne (hT₂.subset (by simp)), _, rfl⟩, (fun _ _ _ _ he => by cases he),
          .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .error e⟩] : List (Event L E))))⟩
      | ok dir =>
        have hmemDir : (⟨.realPath target, .ok dir⟩ : Event L E) ∈ T := hT₂.subset (by simp)
        obtain ⟨t₅, t₆, r₅', rfl, h₅', h₆⟩ := runs_attempt_bind_iff.mp h₄
        obtain ⟨rmeta, rfl, n1, n2, n3⟩ := existsByName_spec h₅'
        have hT₆ : t₆.Sublist T := (List.sublist_append_right _ _).trans hT₄
        have hmemMeta : (⟨.symlinkMetadata (dir / "lakefile.lean"), rmeta⟩ : Event L E) ∈ T := hT₄.subset (by simp)
        cases r₅' with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₆
          exact ⟨.inr ⟨.leanConfig hne hmemDir hmemMeta (n3 ⟨why, rfl⟩), why, rfl⟩,
            (fun _ _ _ _ he => by cases he),
            .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
              ⟨.symlinkMetadata (dir / "lakefile.lean"), rmeta⟩] : List (Event L E))))⟩
        | ok shadowed =>
          cases shadowed with
          | true =>
            obtain ⟨metadata, rfl⟩ := n1 rfl
            dsimp only at h₆
            obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₆
            exact ⟨.inr ⟨.configShadowed hne hmemDir hmemMeta, _, rfl⟩, (fun _ _ _ _ he => by cases he),
              .inl (by simpa using (by quiet_events : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
                ⟨.symlinkMetadata (dir / "lakefile.lean"), .ok metadata⟩] : List (Event L E))))⟩
          | false =>
            obtain ⟨err, rfl, name, code, details, rfl⟩ := n2 rfl
            dsimp only at h₆
            obtain ⟨t₇, t₈, r₆, rfl, h₇, h₈⟩ := runs_attempt_bind_iff.mp h₆
            obtain ⟨t₉, t₁₀, r₉, rfl, h₉, h₁₀⟩ := runs_bind_iff.mp h₇
            obtain rfl := runs_call_iff.mp h₉
            obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₁₀
            have hT₈ : t₈.Sublist T := (List.sublist_append_right _ _).trans hT₆
            have hmemLoad : (⟨.loadRoot sysroot dir, r₉⟩ : Event L E) ∈ T := hT₆.subset (by simp)
            have hpre : Quiet ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok dir⟩,
                ⟨.symlinkMetadata (dir / "lakefile.lean"), .error (.noFileOrDirectory name code details)⟩] : List (Event L E)) := by
              quiet_events
            obtain ⟨l1, l2⟩ := loaded_spec (what := "the configuration") (r := r₉)
            cases hl : loaded "the configuration" r₉ with
            | error why =>
              rw [hl] at h₈
              obtain ⟨rfl, rfl⟩ := h₈
              refine ⟨.inr ⟨.load hne hmem₁ hmemDir hmemMeta rfl hmemLoad (l2 why hl), why, rfl⟩,
                (fun _ _ _ _ he => by cases he), ?_⟩
              rcases l2 why hl with ⟨e, rfl⟩ | ⟨log, rfl⟩
              · exact .inr ⟨_, sysroot, dir, _, name, code, details, .error e, [], by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, quiet_nil⟩
              · exact .inr ⟨_, sysroot, dir, _, name, code, details, .ok (none, log), [], by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, quiet_nil⟩
            | ok root =>
              rw [hl] at h₈
              dsimp only at h₈
              obtain ⟨log, rfl⟩ := l1 root hl
              have hloaded : OutProofLoaded target T root dir :=
                ⟨hne, sysroot, _, name, code, details, log, hmem₁, hmemDir, hmemMeta, rfl, hmemLoad⟩
              by_cases hdt : root.defaultTargets.isEmpty = true
              · rw [ite_eq_left hdt] at h₈
                obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₈
                have hnil : root.defaultTargets = [] := List.isEmpty_iff.mp hdt
                refine ⟨.inr ⟨.emptyTargets hloaded hnil, _, rfl⟩, (fun _ _ _ _ he => by cases he),
                  .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), [],
                    by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, ?_⟩⟩
                dsimp only
                rw [ite_eq_right (by simp [hnil])]
                exact quiet_nil
              · rw [ite_eq_right hdt] at h₈
                have hdt_ne : root.defaultTargets ≠ [] := fun he => hdt (by simp [he])
                cases hfind : root.defaultTargets.find? (fun t => (root.findLib t).isNone) with
                | some bad =>
                  rw [hfind] at h₈
                  dsimp only at h₈
                  obtain ⟨rfl, rfl⟩ := runs_attempt_throw_iff.mp h₈
                  obtain ⟨hnone, as, bs, hdt_eq, -⟩ := List.find?_eq_some_iff_append.mp hfind
                  have hmem_bad : bad ∈ root.defaultTargets := hdt_eq ▸ by simp
                  have hfl_none : root.findLib bad = none := Option.isNone_iff_eq_none.mp hnone
                  refine ⟨.inr ⟨.notLibrary hloaded hmem_bad hfl_none, _, rfl⟩, (fun _ _ _ _ he => by cases he),
                    .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), [],
                      by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl, ?_⟩⟩
                  dsimp only
                  rw [ite_eq_right (fun ⟨_, hall⟩ => by have := hall bad hmem_bad; simp [hfl_none] at this)]
                  exact quiet_nil
                | none =>
                  rw [hfind] at h₈
                  dsimp only at h₈
                  have hall_lib : ∀ tgt ∈ root.defaultTargets, (root.findLib tgt).isSome = true := by
                    intro tgt htgt
                    have hn := List.find?_eq_none.mp hfind tgt htgt
                    cases hlib : root.findLib tgt <;> simp_all
                  obtain ⟨tI, tP, rI, rfl, hI, hP⟩ := runs_attempt_bind_iff.mp h₈
                  obtain ⟨o1, otab, o2⟩ := inputOfShard_spec ((List.sublist_append_left _ _).trans hT₈) hI
                  have hroot : OutProofRoot target T root dir := ⟨hloaded, hdt_ne, hall_lib⟩
                  have hend : tP = [] ∧ b.map (·.2.1.input) = rI.map (·.1.input) ∧
                      ∀ d prep rc plan, b = .ok (d, prep, rc, plan) → d = dir ∧ rI = .ok (prep, rc, plan) := by
                    cases rI with
                    | error why => obtain ⟨rfl, rfl⟩ := hP; exact ⟨rfl, rfl, fun _ _ _ _ he => by cases he⟩
                    | ok triple =>
                      obtain ⟨prep, rc, plan⟩ := triple
                      obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp hP
                      exact ⟨rfl, rfl, fun d prep' rc' plan' he => by cases he; exact ⟨rfl, rfl⟩⟩
                  obtain ⟨rfl, hmap, hsub⟩ := hend
                  refine ⟨?_, fun d prep rc plan he => ?_,
                    .inr ⟨_, sysroot, dir, _, name, code, details, .ok (some root, log), tI,
                      by simp, hpre, by simp [SysrootIs], by simp, by simp, rfl,
                      by dsimp only; rw [ite_eq_left ⟨hdt_ne, hall_lib⟩]; exact o2⟩⟩
                  · rw [hmap]
                    rcases o1 with ⟨f, roots, allow, hb, he', -⟩ | ⟨hf, why, rfl⟩
                    · exact .inl ⟨root, dir, f, roots, allow, hroot, hb, he'⟩
                    · exact .inr ⟨.build hroot hf, why, rfl⟩
                  · obtain ⟨rfl, hi⟩ := hsub d prep rc plan he
                    rcases o1 with ⟨f', roots, allow, hb, -, hcl⟩ | ⟨-, why, hw⟩
                    · obtain ⟨hrc, hinp, hplan, hmemR, hclI⟩ := hcl prep rc plan hi
                      have hc₁ : Clean ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩, ⟨.realPath target, .ok d⟩,
                            ⟨.symlinkMetadata (d / "lakefile.lean"), .error (.noFileOrDirectory name code details)⟩,
                            ⟨.loadRoot sysroot d, .ok (some root, log)⟩] : List (Event L E)) := by
                        intro x hx
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl | rfl | rfl
                        · exact fun hn => by cases hn
                        · rintro ⟨y, hy⟩; cases hy
                        · rintro ⟨e, he, hn⟩; cases he; exact hn _ _ _ rfl
                        · rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> cases hy
                      exact ⟨otab prep rc plan hi,
                        ⟨root, f', roots, allow, hroot,
                          ⟨hmemDir, sysroot, log, _, name, code, details, hmem₁, hmemMeta, rfl, hmemLoad⟩,
                          hb, hrc, hinp, hplan, hmemR⟩,
                        by simpa [List.append_assoc] using hc₁.append hclI⟩
                    · rw [hw] at hi; cases hi

end RegulaSpecification.Effects
