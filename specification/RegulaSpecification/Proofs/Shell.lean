module

public import RegulaSpecification.Proofs.ShellParts
public import RegulaSpecification.Proofs.ReaderOnly
public import RegulaSpecification.Proofs.Owner
import all Init.Data.String.TakeDrop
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
open RegulaSpecification.Language

variable {L E : Type}

theorem quiet_of_saying {t : List (Event L E)} (h : ∀ e ∈ t, e.isOnlySaying = true) : Quiet t := by
  intro e he
  have hs := h e he
  obtain ⟨op, response⟩ := e
  cases op <;> trivial

theorem check_spec {prior t : List (Event L E)} {sysroot : String} {dir tree : FilePath} {o : Outcome}
    (hq : Quiet prior) (hps : SysrootIs prior sysroot)
    (h : Runs (check sysroot dir tree : Prog L E Outcome) t o) :
    Decided (prior ++ t) dir tree o ∧ ReadingPreparation (prior ++ t) dir tree ∧ (o = .admitted → Clean t) ∧
      (∀ e ∈ t, e.isBuild = false ∧ e.isImportForRules = false ∧ NotRemoving e.op) ∧ (∀ l ∈ printed t, IsDetail l) := by
  unfold check at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  have hI : t₁ <:+: prior ++ (t₁ ++ t₂) := ⟨prior, t₂, by simp⟩
  have hsys : SysrootIs (prior ++ (t₁ ++ t₂)) sysroot := by simpa [SysrootIs] using .inl hps
  obtain ⟨g1, g2, g3⟩ := read_spec hI hsys hq hps h₁
  have honly := only_readProject (L := L) (E := E) sysroot dir tree _ _ h₁
  have hprinted₁ : printed t₁ = [] := by
    have hn : t₁.filterMap Event.line? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have := honly e he
      obtain ⟨o', r'⟩ := e
      cases o' <;> first | rfl | exact this.elim
    simp [printed, hn]
  have hrest : ∀ {t' : List (Event L E)}, Details t' →
      (∀ e ∈ t₁ ++ t', e.isBuild = false ∧ e.isImportForRules = false ∧ NotRemoving e.op) ∧
        (∀ l ∈ printed (t₁ ++ t'), IsDetail l) := by
    intro t' hd
    refine ⟨fun e he => ?_, fun l hl => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · have := honly e he
        obtain ⟨o', r'⟩ := e
        cases o' <;> first | exact ⟨rfl, rfl, trivial⟩ | exact this.elim
      · have := hd.1 e he
        obtain ⟨o', r'⟩ := e
        cases o' <;> first | exact ⟨rfl, rfl, trivial⟩ | cases this
    · rw [printed_append, hprinted₁] at hl
      exact hd.2 l (by simpa using hl)
  have hprep : ∀ {t' : List (Event L E)}, Details t' → ReadingPreparation (prior ++ (t₁ ++ t')) dir tree := fun hd => by
    simpa [List.append_assoc] using g3.appendQuiet (quiet_of_saying hd.1)
  cases r with
  | error why =>
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₄
    have hd := say_spec h₃
    have : Details (t₃ ++ ([] : List (Event L E))) := by simpa using hd
    exact ⟨⟨fun he => (by cases he), fun _ => g2 ⟨why, rfl⟩, .inr rfl⟩, hprep this, fun he => (by cases he), hrest this⟩
  | ok x =>
    obtain ⟨reading, lines⟩ := x
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    obtain ⟨t₅, t₆, u', rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₆
    have hd : Details (t₃ ++ (t₅ ++ ([] : List (Event L E)))) := by
      simpa using details_append (sayAll_spec h₃) (say_spec h₅)
    obtain ⟨g4, g5⟩ := g1 reading lines rfl
    have hsay : ∀ e ∈ t₃ ++ (t₅ ++ ([] : List (Event L E))), e.acted? = none := fun e he => acted_of_saying (hd.1 e he)
    have hstands : ∀ p, written (prior ++ (t₁ ++ (t₃ ++ (t₅ ++ [])))) p = written t₁ p := by
      intro p
      rw [written_after_no_acts hq.noActs p]
      exact written_before_no_acts hsay p
    have hback : decision reading = .admitted → ∃ real, (⟨.realPath tree, .ok real⟩ : Event L E) ∈ prior ++ (t₁ ++ (t₃ ++ (t₅ ++ []))) ∧
        ReadBack (prior ++ (t₁ ++ (t₃ ++ (t₅ ++ [])))) real := by
      intro ha
      obtain ⟨real, hm, hb⟩ := (g4 ha).2.1
      refine ⟨real, by simp [hm], ReadBack.prepend_no_acts hq.noActs (ReadBack.append_quiet hb (quiet_of_saying hd.1) ?_)⟩
      intro e he
      exact keeps_of_no_acts (hsay e he)
    refine ⟨⟨fun ha => ⟨reading, (hback ha).choose, (decision_admitted_iff reading).mp ha, (g4 ha).1 _ hstands, (hback ha).choose_spec.1, (hback ha).choose_spec.2⟩,
      fun hne => g5 _ rfl hne, .inl ⟨reading, rfl⟩⟩, hprep hd, fun ho => ?_, hrest hd⟩
    exact (g4 ho).2.2.append (fun e he => not_failed_of_saying (hd.1 e he))

theorem lake_spec {program tree : FilePath} {args : List String} {t : List (Event L E)} {b : Bool}
    (h : Runs (lake program tree args : Prog L E Bool) t b) :
    ∃ pre r post, t = pre ++ ⟨.runLake program tree args, r⟩ :: post ∧ Details pre ∧ Details post ∧
      (b = true ↔ r = .ok 0) := by
  unfold lake at h
  obtain ⟨t₁, t₂, u, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain ⟨t₃, t₄, v, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
  obtain rfl := runs_call_iff.mp h₃
  obtain ⟨t₅, t₆, r, rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
  obtain rfl := runs_call_iff.mp h₅
  have hpre : Details (t₁ ++ [⟨.flush, v⟩]) := by
    refine details_append (say_spec h₁) ⟨fun e he => ?_, fun l hl => ?_⟩
    · have : e = _ := List.mem_singleton.mp he
      subst this
      rfl
    · simp [printed, Event.line?] at hl
  refine ⟨t₁ ++ [⟨.flush, v⟩], r, t₆, by simp, hpre, ?_⟩
  cases r with
  | ok code =>
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₆
    refine ⟨details_nil, ?_⟩
    constructor
    · intro hc
      have : code = 0 := by simpa using hc
      rw [this]
    · intro he
      cases he
      rfl
  | error e =>
    obtain ⟨t₇, t₈, u', rfl, h₇, h₈⟩ := runs_seq_iff.mp h₆
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₈
    exact ⟨by simpa using say_spec h₇, by simp⟩

theorem build_protocol {sysroot : String} {tree : FilePath} {t : List (Event L E)} {b : Bool}
    (h : Runs (build sysroot tree : Prog L E Bool) t b) : BuildProtocol sysroot tree t := by
  unfold build at h
  obtain ⟨t₁, t₂, x, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨program, lakeLib⟩ := x
  dsimp only at h₂
  obtain ⟨pre, r, post, ht, hpre, hpost, -⟩ := lake_spec h₂
  exact ⟨program, lakeLib, t₂, r, rfl, ⟨pre, post, ht, hpre.1, hpost.1⟩⟩

def BuildEvents (t : List (Event L E)) (tree : FilePath) : Prop :=
  (∀ e ∈ t, e.isImportForRules = false) ∧ (∀ l ∈ printed t, IsDetail l) ∧
    ∀ e ∈ t, ∀ p, e.acted? = some p → p = tree

theorem buildEvents_append {a b : List (Event L E)} {tree : FilePath} (ha : BuildEvents a tree)
    (hb : BuildEvents b tree) : BuildEvents (a ++ b) tree := by
  refine ⟨fun e he => ?_, fun l hl => ?_, fun e he p hp => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact ha.1 e he
    · exact hb.1 e he
  · rw [printed_append] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact ha.2.1 l hl
    · exact hb.2.1 l hl
  · rcases List.mem_append.mp he with he | he
    · exact ha.2.2 e he p hp
    · exact hb.2.2 e he p hp

theorem buildEvents_of_details {t : List (Event L E)} {tree : FilePath} (h : Details t) :
    BuildEvents t tree := by
  refine ⟨fun e he => ?_, h.2, fun e he p hp => ?_⟩
  · have := h.1 e he
    obtain ⟨o', r'⟩ := e
    cases o' <;> first | rfl | cases this
  · rw [acted_of_saying (h.1 e he)] at hp
    cases hp

theorem buildEvents_lake {program tree : FilePath} {args : List String} {r}
    {pre post : List (Event L E)} (hpre : Details pre) (hpost : Details post) :
    BuildEvents (pre ++ ⟨.runLake program tree args, r⟩ :: post) tree := by
  have hmid : BuildEvents ([⟨.runLake program tree args, r⟩] : List (Event L E)) tree := by
    refine ⟨fun e he => ?_, fun l hl => ?_, fun e he p hp => ?_⟩
    · have : e = _ := List.mem_singleton.mp he
      subst this
      rfl
    · simp [printed, Event.line?] at hl
    · have : e = _ := List.mem_singleton.mp he
      subst this
      cases hp
      rfl
  have := buildEvents_append (buildEvents_append (buildEvents_of_details (tree := tree) hpre) hmid)
    (buildEvents_of_details (tree := tree) hpost)
  simpa using this

theorem details_not_failed {t : List (Event L E)} (h : Details t) : ∀ e ∈ t, ¬ e.failed :=
  fun e he => not_failed_of_saying (h.1 e he)

theorem build_spec {sysroot : String} {tree : FilePath} {t : List (Event L E)} {b : Bool}
    (h : Runs (build sysroot tree : Prog L E Bool) t b) :
    BuildEvents t tree ∧
      (b = true → (∃ program lakeLib,
        ([⟨.lakeInstall sysroot, (program, lakeLib)⟩, ⟨.runLake program tree ["build", "--wfail"], .ok 0⟩] :
          List (Event L E)).Sublist t) ∧ ∀ e ∈ t, ¬ e.failed) ∧
      (b = false → BuildRejected sysroot tree t) := by
  unfold build at h
  obtain ⟨t₁, t₂, x, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨program, lakeLib⟩ := x
  dsimp only at h₂
  obtain ⟨pre, r, post, rfl, d1, d2, hc⟩ := lake_spec h₂
  have hinstall : BuildEvents ([⟨.lakeInstall sysroot, (program, lakeLib)⟩] : List (Event L E)) tree := by
    refine ⟨fun e he => ?_, fun l hl => ?_, fun e he p hp => ?_⟩
    · have : e = _ := List.mem_singleton.mp he
      subst this
      rfl
    · simp [printed, Event.line?] at hl
    · have : e = _ := List.mem_singleton.mp he
      subst this
      cases hp
  have hfirst := buildEvents_lake (program := program) (tree := tree) (args := ["build", "--wfail"]) (r := r) d1 d2
  refine ⟨by simpa using buildEvents_append hinstall hfirst, fun he => ⟨?_, ?_⟩, fun he => ?_⟩
  · have hr := hc.mp he
    subst hr
    refine ⟨program, lakeLib, ?_⟩
    simp only [List.cons_append, List.nil_append]
    refine List.Sublist.cons_cons _ ?_
    refine List.Sublist.trans ?_ (List.sublist_append_right pre _)
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  · have hr := hc.mp he
    subst hr
    intro e hm
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hm | rfl | hm
    · exact id
    · exact details_not_failed d1 _ hm
    · exact fun hn => hn rfl
    · exact details_not_failed d2 _ hm
  · refine .build (program := program) (lakeLib := lakeLib) (r := r) (by simp) (by simp) fun hr => ?_
    have := hc.mpr hr
    rw [he] at this
    cases this

def LoadOp : Op L E → Prop
  | .runLake .. | .println _ | .flush | .createTempDir | .removeDirAll _ | .leanVersion | .writeFile ..
  | .createDirAll _ => False
  | _ => True

theorem only_readAllowlist (projectDir : FilePath) :
    OnlyAIn LoadOp (readAllowlist projectDir : Attempt L E _) := by
  rw [readAllowlist]
  refine only_seq (only_call trivial) fun r => ?_
  cases r with
  | error e => cases e <;> exact only_pure _
  | ok meta_ =>
    dsimp only
    cases meta_.type with
    | file =>
      refine only_seq (only_call trivial) fun r' => ?_
      cases r' with
      | error _ => exact only_pure _
      | ok text =>
        dsimp only
        cases Regula.Closed.parseAllowlist text <;> exact only_pure _
    | dir | symlink | other =>
      exact only_pure _

theorem only_inputOf (root : Root L) (projectDir : FilePath) (p : Regula.Closed.Profile) :
    OnlyAIn LoadOp (inputOf root projectDir p : Attempt L E _) := by
  have hdefault : ∀ targets, OnlyAIn LoadOp (defaultModules root targets : Attempt L E _) := by
    intro targets
    induction targets with
    | nil => rw [defaultModules]; exact onlyA_pure _
    | cons t ts ih =>
      rw [defaultModules]
      refine onlyA_seq ?_ fun _ => onlyA_seq ih fun _ => onlyA_pure _
      rw [modulesOfTarget]; only_steps
  have hmodules : ∀ names, OnlyAIn LoadOp (readModules root.leanPath root.leanLib root.rootLib names : Attempt L E _) := by
    intro names
    induction names with
    | nil => rw [readModules]; exact onlyA_pure _
    | cons n rest ih =>
      rw [readModules]
      exact onlyA_seq (onlyA_attempt (only_call trivial)) fun _ => onlyA_seq ih fun _ => onlyA_pure _
  rw [inputOf]
  refine onlyA_seq (only_readAllowlist projectDir) fun allow =>
    onlyA_seq (hdefault _) fun modules => onlyA_seq (onlyA_attempt (only_call trivial)) fun env =>
      onlyA_seq ?_ fun f => onlyA_seq (only_pure _) fun i => ?_
  · rw [factsOf]
    exact onlyA_seq (hmodules _) fun _ => onlyA_pure _
  · rw [replayed]
    exact only_seq (only_call trivial) fun r => by cases r <;> exact only_pure _

theorem only_loadTree (sysroot : String) (projectDir tree : FilePath) (p : Regula.Closed.Profile) :
    OnlyAIn LoadOp (loadTree sysroot projectDir tree p : Attempt L E _) := by
  unfold loadTree
  exact onlyA_seq (onlyA_attempt (only_call trivial)) fun dir =>
    onlyA_seq (only_seq (only_call trivial) fun _ => only_pure _) fun _ =>
      onlyA_seq (onlyA_attempt (only_call trivial)) fun _ => only_inputOf _ _ _

theorem only_loadPlain (p : Regula.Closed.Profile) : OnlyAIn LoadOp (loadPlain p : Attempt L E _) := by
  have henv (name why : String) : OnlyAIn LoadOp (requireEnv name why : Attempt L E _) := by
    rw [requireEnv]
    refine only_seq (only_call trivial) fun r => ?_
    cases r <;> exact only_pure _
  unfold loadPlain
  refine onlyA_seq (henv _ _) fun sysroot => onlyA_seq (onlyA_attempt (only_call trivial)) fun dir =>
    onlyA_seq (only_seq (only_call trivial) fun _ => only_pure _) fun root =>
      onlyA_seq (henv _ _) fun received => ?_
  try dsimp only
  split
  · exact onlyA_seq (only_inputOf _ _ _) fun _ => onlyA_pure _
  · exact onlyA_throw _

theorem only_loadProof (target : FilePath) (p : Regula.Closed.Profile) :
    OnlyAIn LoadOp (loadProof target p : Attempt L E _) := by
  have henv (name why : String) : OnlyAIn LoadOp (requireEnv name why : Attempt L E _) := by
    rw [requireEnv]
    refine only_seq (only_call trivial) fun r => ?_
    cases r <;> exact only_pure _
  have hex (path : FilePath) : OnlyAIn LoadOp (existsByName path : Attempt L E Bool) := by
    rw [existsByName]
    refine only_seq (only_call trivial) fun r => ?_
    cases r with
    | ok _ => exact only_pure _
    | error e => cases e <;> exact only_pure _
  unfold loadProof
  split
  · exact onlyA_throw _
  · refine onlyA_seq (henv _ _) fun sysroot => onlyA_seq (onlyA_attempt (only_call trivial)) fun dir =>
      onlyA_seq (hex _) fun shadowed => ?_
    try dsimp only
    split
    · exact onlyA_throw _
    · refine onlyA_seq (only_seq (only_call trivial) fun _ => only_pure _) fun root => ?_
      try dsimp only
      split
      · exact onlyA_throw _
      · try dsimp only
        split
        · exact onlyA_throw _
        · exact onlyA_seq (only_inputOf _ _ _) fun _ => onlyA_pure _

theorem only_inputOfShard (root : Root L) (projectDir : FilePath) (p : Regula.Closed.Profile)
    (shard : Regula.ShardReceipt.ShardSpec) :
    OnlyAIn LoadOp (inputOfShard root projectDir p shard : Attempt L E _) := by
  have hdefault : ∀ targets, OnlyAIn LoadOp (defaultModules root targets : Attempt L E _) := by
    intro targets
    induction targets with
    | nil => rw [defaultModules]; exact onlyA_pure _
    | cons t ts ih =>
      rw [defaultModules]
      refine onlyA_seq ?_ fun _ => onlyA_seq ih fun _ => onlyA_pure _
      rw [modulesOfTarget]; only_steps
  have hmodules : ∀ names, OnlyAIn LoadOp (readModules root.leanPath root.leanLib root.rootLib names : Attempt L E _) := by
    intro names
    induction names with
    | nil => rw [readModules]; exact onlyA_pure _
    | cons n rest ih =>
      rw [readModules]
      exact onlyA_seq (onlyA_attempt (only_call trivial)) fun _ => onlyA_seq ih fun _ => onlyA_pure _
  rw [inputOfShard]
  refine onlyA_seq (only_readAllowlist projectDir) fun allow =>
    onlyA_seq (hdefault _) fun modules => onlyA_seq (onlyA_attempt (only_call trivial)) fun env =>
      onlyA_seq ?_ fun f => onlyA_seq (only_pure _) fun i => ?_
  · rw [factsOf]
    exact onlyA_seq (hmodules _) fun _ => onlyA_pure _
  · rw [replayedShard]
    dsimp only
    cases Regula.ReplayPartition.buildPlan (f.replayConstants i.input) with
    | error _ => exact only_pure _
    | ok _ => exact only_seq (only_call trivial) fun r => by cases r <;> exact only_pure _

theorem only_loadPlainShard (p : Regula.Closed.Profile) (shard : Regula.ShardReceipt.ShardSpec) :
    OnlyAIn LoadOp (loadPlainShard p shard : Attempt L E _) := by
  have henv (name why : String) : OnlyAIn LoadOp (requireEnv name why : Attempt L E _) := by
    rw [requireEnv]
    refine only_seq (only_call trivial) fun r => ?_
    cases r <;> exact only_pure _
  unfold loadPlainShard
  refine onlyA_seq (henv _ _) fun sysroot => onlyA_seq (onlyA_attempt (only_call trivial)) fun dir =>
    onlyA_seq (only_seq (only_call trivial) fun _ => only_pure _) fun root =>
      onlyA_seq (henv _ _) fun received => ?_
  try dsimp only
  split
  · exact onlyA_seq (only_inputOfShard _ _ _ _) fun _ => onlyA_pure _
  · exact onlyA_throw _

theorem only_loadProofShard (target : FilePath) (p : Regula.Closed.Profile)
    (shard : Regula.ShardReceipt.ShardSpec) :
    OnlyAIn LoadOp (loadProofShard target p shard : Attempt L E _) := by
  have henv (name why : String) : OnlyAIn LoadOp (requireEnv name why : Attempt L E _) := by
    rw [requireEnv]
    refine only_seq (only_call trivial) fun r => ?_
    cases r <;> exact only_pure _
  have hex (path : FilePath) : OnlyAIn LoadOp (existsByName path : Attempt L E Bool) := by
    rw [existsByName]
    refine only_seq (only_call trivial) fun r => ?_
    cases r with
    | ok _ => exact only_pure _
    | error e => cases e <;> exact only_pure _
  unfold loadProofShard
  split
  · exact onlyA_throw _
  · refine onlyA_seq (henv _ _) fun sysroot => onlyA_seq (onlyA_attempt (only_call trivial)) fun dir =>
      onlyA_seq (hex _) fun shadowed => ?_
    try dsimp only
    split
    · exact onlyA_throw _
    · refine onlyA_seq (only_seq (only_call trivial) fun _ => only_pure _) fun root => ?_
      try dsimp only
      split
      · exact onlyA_throw _
      · try dsimp only
        split
        · exact onlyA_throw _
        · exact onlyA_seq (only_inputOfShard _ _ _ _) fun _ => onlyA_pure _

theorem printed_of_load {α : Type} {x : Attempt L E α} (hx : OnlyAIn LoadOp x) {t : List (Event L E)}
    {b : Except String α} (h : Runs x.run t b) : printed t = [] := by
  have hn : t.filterMap Event.line? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro e he
    have := hx _ _ h e he
    obtain ⟨o', r'⟩ := e
    cases o' <;> first | rfl | exact this.elim
  simp [printed, hn]

theorem sayCoverage_spec {r : Except String Regula.Closed.Prepared} {t : List (Event L E)} {u : Unit}
    (h : Runs (sayCoverage r : Prog L E Unit) t u) : Details t := by
  cases r with
  | ok prep =>
    rw [sayCoverage] at h
    exact say_spec h
  | error e =>
    rw [sayCoverage] at h
    obtain ⟨rfl, -⟩ := runs_pure_iff.mp h
    exact details_nil

theorem rules_spec {T t : List (Event L E)} {sysroot : String} {dir tree : FilePath} {p : Regula.Closed.Profile}
    {v : Regula.Closed.Verdict} (hT : t.Sublist T)
    (h : Runs (rules (loadTree sysroot dir tree p) : Prog L E _) t v) :
    (∃ result, Loaded (TreeRoot sysroot dir tree) (TreeReason sysroot dir tree) T p result ∧
      v = (Regula.Closed.decision result).verdict) ∧
      (∀ l ∈ printed t, IsDetail l) ∧ (∀ e ∈ t, ReloadOp e.op ∧ e.isBuild = false) ∧
      (v = .pass → Clean t) ∧ RulesPreparation sysroot tree t := by
  unfold rules at h
  obtain ⟨t₁, t₂, result, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
  obtain ⟨t₅, t₆, u', rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
  obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₆
  obtain ⟨l1, l2, l3⟩ := loadTree_spec ((List.sublist_append_left _ _).trans hT) h₁
  have hdec : Regula.Closed.decisionPrepared result = Regula.Closed.decision (result.map (·.input)) :=
    Regula.Closed.decisionPrepared_eq fun prep hp => (l2 prep hp).1
  have hd : Details (t₃ ++ (t₅ ++ ([] : List (Event L E)))) := by
    simpa using details_append (sayCoverage_spec h₃) (sayAll_spec h₅)
  refine ⟨⟨result.map (·.input), l1, congrArg Regula.Closed.Report.verdict hdec⟩, fun l hl => ?_, fun e he => ?_,
    fun hv e he => ?_, l3.appendQuiet (quiet_of_saying hd.1)⟩
  · rw [printed_append, printed_of_load (only_loadTree _ _ _ _) h₁] at hl
    exact hd.2 l (by simpa using hl)
  · rcases List.mem_append.mp he with he | he
    · have := only_loadTree (L := L) (E := E) sysroot dir tree p _ _ h₁ e he
      obtain ⟨o', r'⟩ := e
      cases o' <;> first | exact ⟨trivial, rfl⟩ | exact this.elim
    · have := hd.1 e he
      obtain ⟨o', r'⟩ := e
      cases o' <;> first | exact ⟨trivial, rfl⟩ | cases this
  · rw [hdec] at hv
    obtain ⟨i, hi, -⟩ := RegulaSpecification.Loader.decision_pass hv
    have hok : ∃ prep, result = .ok prep := by
      cases result with
      | error why => cases hi
      | ok prep => exact ⟨prep, rfl⟩
    obtain ⟨prep, rfl⟩ := hok
    rcases List.mem_append.mp he with he | he
    · exact (l2 prep rfl).2 e he
    · exact details_not_failed hd e he

structure GateEvents (tRead tGate : List (Event L E)) (dir tree : FilePath) (p : Regula.Closed.Profile)
    (report : Report) : Prop where
  quiet : ∀ e ∈ tRead, e.isBuild = false ∧ e.isImportForRules = false ∧ NotRemoving e.op
  decided : ∃ o, Decided tRead dir tree o ∧ (o = .admitted → ∀ e ∈ tRead, ¬ e.failed) ∧
    (o ≠ .admitted → tGate = [] ∧ report = (match o with
      | .refused => Report.refused
      | .proofOnly => Report.proofOnly
      | _ => Report.incomplete)) ∧
    (o = .admitted → ∃ sysroot tBuild tRules, SysrootIs tRead sysroot ∧ tGate = tBuild ++ tRules ∧
      BuildAndRules sysroot tBuild tRules dir tree p report)
  healthy : report = .full .pass → ∀ e ∈ tRead ++ tGate, ¬ e.failed
  lines : (∀ l ∈ printed tRead, IsDetail l) ∧ ∀ l ∈ printed tGate, IsDetail l
  readPrepared : ReadingPreparation tRead dir tree
  gateActs : ∀ e ∈ tGate, ∀ path, e.acted? = some path → path = tree

theorem gateIn_spec {p : Regula.Closed.Profile} {dir tree : FilePath} {t : List (Event L E)} {report : Report}
    (h : Runs (gateIn p dir tree : Prog L E Report) t report) :
    ∃ tRead tGate, t = tRead ++ tGate ∧ GateEvents tRead tGate dir tree p report := by
  unfold gateIn at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  cases r with
  | none =>
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₄
    have hd := say_spec h₃
    refine ⟨[⟨.getEnv "LEAN_SYSROOT", none⟩] ++ t₃, [], by simp, ?_⟩
    refine { quiet := ?_, decided := ⟨.incomplete, ⟨fun he => (by cases he), fun _ =>
                 .failed (e := ⟨.getEnv "LEAN_SYSROOT", none⟩) (by simp) .sysroot rfl, .inr rfl⟩,
               fun he => (by cases he), fun _ => ⟨rfl, rfl⟩, fun he => (by cases he)⟩,
             healthy := fun he => (by cases he),
             lines := ⟨?_, by simp [printed]⟩,
             readPrepared := .inl ((quiet_one (o := .getEnv "LEAN_SYSROOT") (r := none) trivial).append (quiet_of_saying hd.1)), gateActs := by simp }
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨rfl, rfl, trivial⟩
      · have := hd.1 e he
        obtain ⟨o', r'⟩ := e
        cases o' <;> first | exact ⟨rfl, rfl, trivial⟩ | cases this
    · intro l hl
      rw [printed_append] at hl
      exact hd.2 l (by simpa [printed, Event.line?] using hl)
  | some sysroot =>
    unfold Regula.Language.gate at h₂
    obtain ⟨t₃, t₄, o, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    have hsys : SysrootIs ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] ++ t₃ : List (Event L E)) sysroot := by simp [SysrootIs]
    obtain ⟨c1, hprepared, c3, c4, c5⟩ := check_spec (prior := [⟨.getEnv "LEAN_SYSROOT", some sysroot⟩])
      (quiet_one trivial) (by simp [SysrootIs]) h₃
    have hquiet : ∀ e ∈ ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] : List (Event L E)) ++ t₃,
        e.isBuild = false ∧ e.isImportForRules = false ∧ NotRemoving e.op := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨rfl, rfl, trivial⟩
      · exact c4 e he
    have hlines : ∀ l ∈ printed (([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] : List (Event L E)) ++ t₃),
        IsDetail l := by
      intro l hl
      rw [printed_append] at hl
      exact c5 l (by simpa [printed, Event.line?] using hl)
    refine ⟨[⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] ++ t₃, t₄, by simp, ?_⟩
    cases o with
    | refused =>
      obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₄
      exact { quiet := hquiet, decided := ⟨.refused, c1, fun he => (by cases he), fun _ => ⟨rfl, rfl⟩, fun he => (by cases he)⟩,
              healthy := fun he => (by cases he), lines := ⟨hlines, by simp [printed]⟩, readPrepared := hprepared, gateActs := by simp }
    | incomplete =>
      obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₄
      exact { quiet := hquiet, decided := ⟨.incomplete, c1, fun he => (by cases he), fun _ => ⟨rfl, rfl⟩, fun he => (by cases he)⟩,
              healthy := fun he => (by cases he), lines := ⟨hlines, by simp [printed]⟩, readPrepared := hprepared, gateActs := by simp }
    | proofOnly =>
      obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₄
      exact { quiet := hquiet, decided := ⟨.proofOnly, c1, fun he => (by cases he), fun _ => ⟨rfl, rfl⟩, fun he => (by cases he)⟩,
              healthy := fun he => (by cases he), lines := ⟨hlines, by simp [printed]⟩, readPrepared := hprepared, gateActs := by simp }
    | admitted =>
      have hnoFail : Outcome.admitted = Outcome.admitted →
          ∀ e ∈ ([⟨.getEnv "LEAN_SYSROOT", some sysroot⟩] : List (Event L E)) ++ t₃, ¬ e.failed :=
        fun _ => (clean_one (fun hn => by cases hn)).append (c3 rfl)
      obtain ⟨t₅, t₆, c, rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
      obtain ⟨b1, b2, b3⟩ := build_spec h₅
      have protocol := build_protocol h₅
      cases c with
      | false =>
        obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₆
        exact { quiet := hquiet,
                decided := ⟨.admitted, c1, hnoFail, fun he => absurd rfl he, fun _ =>
                  ⟨sysroot, t₅, [], hsys, by simp, protocol, by simp,
                    .inr ⟨rfl, by simp, b3 rfl⟩, .inl quiet_nil⟩⟩,
                healthy := fun he => (by cases he),
                lines := ⟨hlines, by simpa using b1.2.1⟩, readPrepared := hprepared,
                gateActs := by simpa using b1.2.2 }
      | true =>
        rw [ite_eq_left rfl] at h₆
        obtain ⟨t₇, t₈, v, rfl, h₇, h₈⟩ := runs_seq_iff.mp h₆
        obtain ⟨rfl, rfl⟩ := runs_pure_iff.mp h₈
        simp only [List.append_nil] at h₇ ⊢
        obtain ⟨⟨result, r1, rfl⟩, r2, r3, r5, r6⟩ := rules_spec (List.Sublist.refl _) h₇
        obtain ⟨⟨program, lakeLib, hsub⟩, hb⟩ := b2 rfl
        refine { quiet := hquiet,
                 decided := ⟨.admitted, c1, hnoFail, fun he => absurd rfl he, fun _ =>
                   ⟨sysroot, t₅, t₇, hsys, rfl, protocol, fun e he => (r3 e he).1,
                     .inl ⟨program, lakeLib, result, fun e he => (r3 e he).2, hsub, r1, rfl⟩, r6⟩⟩,
                 healthy := ?_,
                 lines := ⟨hlines, ?_⟩, readPrepared := hprepared, gateActs := ?_ }
        · intro hrep e he
          rcases List.mem_append.mp he with he | he
          · exact hnoFail rfl e he
          · rcases List.mem_append.mp he with he | he
            · exact hb e he
            · exact r5 (Report.full.inj hrep) e he
        · intro l hl
          rw [printed_append] at hl
          rcases List.mem_append.mp hl with hl | hl
          · exact b1.2.1 l hl
          · exact r2 l hl
        · intro e he p' hp'
          rcases List.mem_append.mp he with he | he
          · exact b1.2.2 e he p' hp'
          · have := (r3 e he).1
            obtain ⟨o', r'⟩ := e
            cases o' <;> first | exact this.elim | cases hp'

theorem confined_of {tRead tGate last : List (Event L E)} {dir tree : FilePath} {tmp r}
    (hr : ReadActs tRead dir tree) (hg : ∀ e ∈ tGate, ∀ path, e.acted? = some path → path = tree)
    (hl : ∀ e ∈ last, e.isOnlySaying = true) :
    Confined (⟨.createTempDir, tmp⟩ :: tRead ++ tGate ++ ⟨.removeDirAll tree, r⟩ :: last) dir tree := by
  have hrest : ∀ e ∈ ⟨.createTempDir, tmp⟩ :: tRead ++ tGate ++ ⟨.removeDirAll tree, r⟩ :: last,
      e ∈ tRead ∨ ∀ path, e.acted? = some path → path = tree := by
    intro e he
    simp only [List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with rfl | (he | he) | rfl | he
    · exact .inr fun path hp => by cases hp
    · exact .inl he
    · exact .inr (hg e he)
    · exact .inr fun path hp => by cases hp; rfl
    · exact .inr fun path hp => by
        rw [acted_of_saying (hl e he)] at hp
        cases hp
  rcases hr with hr | ⟨project, real, hp, hreal, ha, hin⟩
  · refine .inl fun e he path hpath => ?_
    rcases hrest e he with h' | h'
    · rw [hr e h'] at hpath
      cases hpath
    · exact h' path hpath
  · refine .inr ⟨project, real, by simp [hp], by simp [hreal], ha, fun e he path hpath => ?_⟩
    rcases hrest e he with h' | h'
    · refine .inr ?_
      exact hin e h' path hpath
    · exact .inl (h' path hpath)

theorem runFull_spec {p : Regula.Closed.Profile} {dir : FilePath} {t : List (Event L E)} {c : UInt32}
    (h : Runs (runFull p dir : Prog L E UInt32) t c) : FullRun t dir p c := by
  unfold runFull at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  cases r with
  | error e =>
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    have h₄' : Runs (finish Report.incomplete.label Report.incomplete.exitCode : Prog L E UInt32) t₄ c := h₄
    obtain ⟨hc, r', rfl⟩ := finish_spec h₄'
    have hd := say_spec h₃
    refine .inl ⟨e, t₃ ++ [⟨.println Report.incomplete.label, r'⟩], by simp, hc, ?_, fun x hx => ?_⟩
    · refine ⟨[⟨.createTempDir, .error e⟩] ++ t₃, r', by simp, reportLabel_no_break _, fun l hl => ?_⟩
      rw [printed_append] at hl
      exact hd.2 l (by simpa [printed, Event.line?] using hl)
    · rcases List.mem_append.mp hx with hx | hx
      · exact hd.1 x hx
      · have : x = _ := List.mem_singleton.mp hx
        subst this
        rfl
  | ok tree =>
    obtain ⟨t₃, t₄, report, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    obtain ⟨tRead, tGate, rfl, G⟩ := gateIn_spec h₃
    obtain ⟨t₅, t₆, r₅, rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
    obtain rfl := runs_call_iff.mp h₅
    have hlast : ∃ last r', t₆ = last ++ [⟨.println (report.labelOn dir.toString), r'⟩] ∧ Details last ∧ c = report.exitCode := by
      cases r₅ with
      | ok u =>
        obtain ⟨hc, r', rfl⟩ := finish_spec h₆
        exact ⟨[], r', rfl, details_nil, hc⟩
      | error e =>
        obtain ⟨t₇, t₈, u, rfl, h₇, h₈⟩ := runs_seq_iff.mp h₆
        obtain ⟨hc, r', rfl⟩ := finish_spec h₈
        exact ⟨t₇, r', rfl, say_spec h₇, hc⟩
    obtain ⟨last, r', rfl, hd, hc⟩ := hlast
    obtain ⟨o, hdec, hnf, hn, ha⟩ := G.decided
    have hsaying : Confined (⟨.createTempDir, .ok tree⟩ :: tRead ++ tGate ++
        ⟨.removeDirAll tree, r₅⟩ :: (last ++ [⟨.println (report.labelOn dir.toString), r'⟩])) dir tree := by
      refine confined_of G.readPrepared.readActs G.gateActs fun e he => ?_
      rcases List.mem_append.mp he with he | he
      · exact hd.1 e he
      · have : e = _ := List.mem_singleton.mp he
        subst this
        rfl
    have hlastSaying : ∀ e ∈ last ++ [⟨.println (report.labelOn dir.toString), r'⟩], e.isOnlySaying = true := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hd.1 e he
      · have : e = _ := List.mem_singleton.mp he
        subst this
        rfl
    refine .inr ⟨tree, tRead, tGate, r₅, last ++ [⟨.println (report.labelOn dir.toString), r'⟩], by simp, fun e he => ⟨(G.quiet e he).1, (G.quiet e he).2.1⟩, hlastSaying, o, report,
      hdec, hnf, hn, ha, hc, ?_, hsaying, ?_, fun e he => (G.quiet e he).2.2, G.readPrepared⟩
    rotate_left
    · intro hzero e he
      have hrep : report = .full .pass := (Report.exitCode_eq_zero_iff report).mp (hc.symm.trans hzero)
      have he' : e = ⟨.createTempDir, .ok tree⟩ ∨ e ∈ tRead ++ tGate ∨ e = ⟨.removeDirAll tree, r₅⟩ ∨
          e ∈ last ++ [⟨.println (report.labelOn dir.toString), r'⟩] := by
        simpa [List.mem_append, or_assoc] using he
      rcases he' with rfl | he | rfl | he
      · rintro ⟨x, hx⟩
        cases hx
      · exact G.healthy hrep e he
      · exact id
      · exact not_failed_of_saying (hlastSaying e he)
    refine ⟨⟨.createTempDir, .ok tree⟩ :: tRead ++ tGate ++ ⟨.removeDirAll tree, r₅⟩ :: last,
      r', by simp, reportLabelOn_no_break _ _, ?_⟩
    intro l hl
    simp only [List.cons_append, printed, List.filterMap_cons, List.filterMap_append, Event.line?,
      List.flatMap_append, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact G.lines.1 l hl
    · exact G.lines.2 l hl
    · exact hd.2 l hl

private theorem reportProof_spec (RootPred : List (Event L E) → Root L → FilePath → Prop)
    (ReasonPred : List (Event L E) → Prop)
    (Witness : FilePath → List (Event L E) → Prop)
    (Prep : List (Event L E) → Prop)
    (load : Attempt L E (FilePath × Regula.Closed.Prepared))
    (prior t : List (Event L E)) (p : Regula.Closed.Profile) (c : UInt32)
    (honly : OnlyAIn LoadOp load)
    (hprior_act : ∀ e ∈ prior, e.acted? = none)
    (hprior_ok : ∀ e ∈ prior, ¬ e.failed)
    (hprior_line : printed prior = [])
    (hprep : ∀ {a b}, Prep a → Quiet b → Prep (a ++ b))
    (hload : ∀ {t₁ t₂ b}, t = t₁ ++ t₂ → Runs load.run t₁ b →
      Loaded RootPred ReasonPred (prior ++ t) p (b.map (·.2.input)) ∧
        (∀ d prep, b = .ok (d, prep) → prep.tables = prep.input.tables ∧ Witness d (prior ++ t) ∧ Clean t₁) ∧
        Prep (prior ++ t₁))
    (h : Runs (reportProof load : Prog L E UInt32) t c) :
    ∃ result, Loaded RootPred ReasonPred (prior ++ t) p result ∧
      c = (Regula.Closed.decision result).verdict.exitCode ∧
      (match (Regula.Closed.decision result).verdict with
        | .pass => ∃ subject : FilePath,
            EndsWith (prior ++ t) (Regula.Closed.Verdict.pass.proofLineOn subject.toString) ∧
            Witness subject (prior ++ t)
        | v => EndsWith (prior ++ t) v.proofLine) ∧
      (∀ e ∈ prior ++ t, e.acted? = none) ∧ (c = 0 → ∀ e ∈ prior ++ t, ¬ e.failed) ∧ Prep (prior ++ t) := by
  unfold reportProof at h
  obtain ⟨t₁, t₂, result, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain ⟨l1, ls, hpr⟩ := hload rfl h₁
  have hmap : (result.map (·.2)).map (·.input) = result.map (·.2.input) := by
    cases result <;> rfl
  have hdec : Regula.Closed.decisionPrepared (result.map (·.2)) = Regula.Closed.decision (result.map (·.2.input)) := by
    rw [← hmap]
    refine Regula.Closed.decisionPrepared_eq fun prep hp => ?_
    cases result with
    | error why => cases hp
    | ok x =>
      simp only [Except.map, Except.ok.injEq] at hp
      subst hp
      exact (ls x.1 x.2 rfl).1
  have ho := honly _ _ h₁
  cases result with
  | error why =>
    obtain ⟨hc, hend, hsay⟩ := finishProof_spec h₂
    have hv : (Regula.Closed.decision (.error why)).verdict = .incomplete :=
      RegulaSpecification.Loader.decision_failed why
    rw [show Regula.Closed.decisionPrepared (.error why) = _ from hdec] at hc hend
    simp only [Except.map] at hc hend l1
    refine ⟨.error why, l1, hc, ?_, fun e he => ?_, fun hzero => ?_, ?_⟩
    · rw [hv] at hend ⊢
      obtain ⟨pre, r, rfl, hn, hp⟩ := hend
      refine ⟨prior ++ (t₁ ++ pre), r, by simp [List.append_assoc], hn, fun l hl => ?_⟩
      have hl' : l ∈ printed (prior ++ (t₁ ++ pre)) := hl
      rw [printed_append, printed_append, hprior_line, printed_of_load honly h₁] at hl'
      exact hp l (by simpa using hl')
    · rcases List.mem_append.mp he with he | he
      · exact hprior_act e he
      · rcases List.mem_append.mp he with he | he
        · have := ho e he
          obtain ⟨o', r'⟩ := e
          cases o' <;> first | rfl | exact this.elim
        · exact acted_of_saying (hsay e he)
    · rw [hv] at hc
      exact absurd (hc.symm.trans hzero) (by decide)
    · simpa [List.append_assoc] using hprep hpr (quiet_of_saying hsay)
  | ok x =>
    obtain ⟨dir, prepared⟩ := x
    obtain ⟨-, hdir, hclean⟩ := ls dir prepared rfl
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    have hd := say_spec h₃
    obtain ⟨hc, hend, hsay⟩ := finishPlain_spec h₄
    rw [show Regula.Closed.decisionPrepared (.ok prepared) = _ from hdec] at hc hend
    simp only [Except.map] at hc hend l1
    have hend' : EndsWith (prior ++ (t₁ ++ (t₃ ++ t₄)))
        ((Regula.Closed.decision (.ok prepared.input)).verdict.proofLineOn dir.toString) := by
      obtain ⟨pre, r, rfl, hn, hp⟩ := hend
      refine ⟨prior ++ (t₁ ++ (t₃ ++ pre)), r, by simp [List.append_assoc], hn, fun l hl => ?_⟩
      have hl' : l ∈ printed (prior ++ (t₁ ++ (t₃ ++ pre))) := hl
      rw [printed_append, printed_append, printed_append, hprior_line, printed_of_load honly h₁] at hl'
      simp only [List.nil_append, List.mem_append] at hl'
      rcases hl' with hl' | hl'
      · exact hd.2 l hl'
      · exact hp l hl'
    refine ⟨.ok prepared.input, l1, hc, ?_, fun e he => ?_, fun _ e he => ?_, ?_⟩
    · cases hv : (Regula.Closed.decision (.ok prepared.input)).verdict with
      | pass =>
        rw [hv] at hend'
        exact ⟨dir, hend', hdir⟩
      | fail =>
        rw [hv] at hend'
        exact hend'
      | incomplete =>
        rw [hv] at hend'
        exact hend'
    · rcases List.mem_append.mp he with he | he
      · exact hprior_act e he
      · rcases List.mem_append.mp he with he | he
        · have := ho e he
          obtain ⟨o', r'⟩ := e
          cases o' <;> first | rfl | exact this.elim
        · rcases List.mem_append.mp he with he | he
          · exact acted_of_saying (hd.1 e he)
          · exact acted_of_saying (hsay e he)
    · rcases List.mem_append.mp he with he | he
      · exact hprior_ok e he
      · rcases List.mem_append.mp he with he | he
        · exact hclean e he
        · rcases List.mem_append.mp he with he | he
          · exact details_not_failed hd e he
          · exact not_failed_of_saying (hsay e he)
    · simpa [List.append_assoc] using hprep hpr
        ((quiet_of_saying hd.1).append (quiet_of_saying hsay))

theorem runPlain_spec {p : Regula.Closed.Profile} {t : List (Event L E)} {c : UInt32} {v}
    (h : Runs (runPlain p : Prog L E UInt32) t c) : PlainRun (⟨.leanVersion, v⟩ :: t) p c := by
  unfold runPlain at h
  exact reportProof_spec PlainRoot PlainReason
    (fun subject T => (⟨.realPath ".", .ok subject⟩ : Event L E) ∈ T ∧
      ∃ sysroot root log, (⟨.loadWorkspace sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ T ∧ PlainRoot T root subject)
    PlainPreparation (loadPlain p) [⟨.leanVersion, v⟩] t p c
    (only_loadPlain p) (fun e he => by cases List.mem_singleton.mp he; rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact id) rfl
    (fun ha hb => ha.appendQuiet hb)
    (fun {t₁ t₂ b} ht h₁ => by
      subst ht
      exact loadPlain_spec (prior := [⟨.leanVersion, v⟩])
        ((List.sublist_append_left t₁ t₂).trans (List.sublist_cons_self _ _)) (quiet_one trivial) h₁)
    h

theorem runProof_spec {p : Regula.Closed.Profile} {target : FilePath} {t : List (Event L E)} {c : UInt32}
    (h : Runs (runProof p target : Prog L E UInt32) t c) : OutProofRun t target p c := by
  unfold runProof at h
  exact reportProof_spec (OutProofRoot target) (OutProofReason target)
    (fun subject T => (⟨.realPath target, .ok subject⟩ : Event L E) ∈ T ∧
      ∃ sysroot root log err name code details,
        SysrootIs T sysroot ∧
        (⟨.symlinkMetadata (subject / "lakefile.lean"), .error err⟩ : Event L E) ∈ T ∧
        err = .noFileOrDirectory name code details ∧
        (⟨.loadRoot sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ T ∧ OutProofRoot target T root subject)
    (OutProofPreparation target) (loadProof target p) [] t p c
    (only_loadProof target p) (fun _ he => by cases he) (fun _ he => by cases he) rfl
    (fun ha hb => ha.appendQuiet hb)
    (fun {t₁ t₂ b} ht h₁ => by
      subst ht
      exact loadProof_spec (List.sublist_append_left t₁ t₂) h₁)
    h

private theorem receiptWriteOk_printed {receiptPath : FilePath} {text : String} {t : List (Event L E)}
    (h : ReceiptWriteOk receiptPath text t) : printed t = [] := by
  obtain ⟨_, _, rfl⟩ := h
  simp [printed, Event.line?]

private theorem receiptWriteFailed_printed {receiptPath : FilePath} {text : String} {t : List (Event L E)}
    (h : ReceiptWriteFailed receiptPath text t) : printed t = [] := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [printed, Event.line?]

private theorem receiptWriteOk_clean {receiptPath : FilePath} {text : String} {t : List (Event L E)}
    (h : ReceiptWriteOk receiptPath text t) : Clean t := by
  obtain ⟨rmeta, hallow, rfl⟩ := h
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · rcases hallow with ⟨name, code, details, rfl⟩ | ⟨meta_, rfl, -⟩
    · rintro ⟨e', he', hne⟩
      cases he'
      exact hne name code details rfl
    · rintro ⟨e', he', -⟩
      cases he'
  · rintro ⟨e', he'⟩
    cases he'

private theorem reportShard_spec (RootPred : List (Event L E) → Root L → FilePath → Prop)
    (ReasonPred : List (Event L E) → Prop)
    (Witness : FilePath → Root L → List (Event L E) → Prop)
    (Prep : List (Event L E) → Prop)
    (version commit : String) (hpin : (version, commit) = Regula.Closed.pinnedLean)
    (route : Regula.ShardReceipt.ShardRoute)
    (load : Attempt L E (FilePath × Regula.Closed.Prepared × Std.HashMap Name Lean.ConstantInfo × Regula.ReplayPartition.ReplayPlan))
    (prior t : List (Event L E)) (p : Regula.Closed.Profile)
    (shard : Regula.ShardReceipt.ShardSpec) (receiptPath : FilePath) (c : UInt32)
    (honly : OnlyAIn LoadOp load)
    (hprior_act : ∀ e ∈ prior, e.acted? = none)
    (hprior_ok : ∀ e ∈ prior, ¬ e.failed)
    (hprior_line : printed prior = [])
    (hprep : ∀ {a b}, Prep a → Quiet b → Prep (a ++ b))
    (hload : ∀ {T t₁ b}, t₁.Sublist T → Runs load.run t₁ b →
      LoadedShard RootPred ReasonPred shard T p (b.map (·.2.1.input)) ∧
        (∀ d prep rc plan, b = .ok (d, prep, rc, plan) → prep.tables = prep.input.tables ∧
          (∃ root f roots allow, RootPred T root d ∧ Witness d root T ∧ BuildRead T root d f roots allow ∧
            rc = f.replayConstants prep.input ∧
            f.input roots p allow = .ok prep.input ∧
            Regula.ReplayPartition.buildPlan (f.replayConstants prep.input) = .ok plan ∧
            (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ T) ∧ Clean t₁) ∧
        Prep (prior ++ t₁))
    (h : Runs (reportShard version commit route p shard receiptPath load : Prog L E UInt32) t c) :
    ShardRun RootPred ReasonPred Witness Prep route (prior ++ t) p shard receiptPath c := by
  unfold reportShard at h
  obtain ⟨t₁, t₂, result, rfl, h₁, h₂⟩ := runs_seq_iff.mp h
  obtain ⟨l1, ls, hpr⟩ := hload ((List.sublist_append_left t₁ t₂).trans (List.sublist_append_right prior _)) h₁
  have hmap : (result.map (·.2.1)).map (·.input) = result.map (·.2.1.input) := by
    cases result <;> rfl
  have hdec : Regula.Closed.decisionPrepared (result.map (·.2.1)) = Regula.Closed.decision (result.map (·.2.1.input)) := by
    rw [← hmap]
    refine Regula.Closed.decisionPrepared_eq fun prep hp => ?_
    cases result with
    | error why => cases hp
    | ok x =>
      simp only [Except.map, Except.ok.injEq] at hp
      subst hp
      exact (ls x.1 x.2.1 x.2.2.1 x.2.2.2 rfl).1
  have ho := honly _ _ h₁
  have hloadAct : ∀ e ∈ t₁, e.acted? = none := by
    intro e he
    have := ho e he
    obtain ⟨o', r'⟩ := e
    cases o' <;> first | rfl | exact this.elim
  cases result with
  | error why =>
    obtain ⟨hc, hend, hsay⟩ := finishShard_spec h₂
    have hv : (Regula.Closed.decision (.error why)).verdict = .incomplete :=
      RegulaSpecification.Loader.decision_failed why
    rw [show Regula.Closed.decisionPrepared (.error why) = _ from hdec] at hc hend
    simp only [Except.map] at hc hend l1
    refine ⟨.error why, l1, ?_⟩
    rw [hv] at hc hend ⊢
    refine ⟨hc, ?_, fun e he => ?_, by simpa [List.append_assoc] using hprep hpr (quiet_of_saying hsay)⟩
    · obtain ⟨pre, r, rfl, hn, hp⟩ := hend
      refine ⟨prior ++ (t₁ ++ pre), r, by simp [List.append_assoc], hn, fun l hl => ?_⟩
      have hl' : l ∈ printed (prior ++ (t₁ ++ pre)) := hl
      rw [printed_append, printed_append, hprior_line, printed_of_load honly h₁] at hl'
      exact hp l (by simpa using hl')
    · rcases List.mem_append.mp he with he | he
      · exact hprior_act e he
      · rcases List.mem_append.mp he with he | he
        · exact hloadAct e he
        · exact acted_of_saying (hsay e he)
  | ok quad =>
    obtain ⟨dir, prepared, constants, plan⟩ := quad
    obtain ⟨-, -, hclean⟩ := ls dir prepared constants plan rfl
    obtain ⟨t₃, t₄, u, rfl, h₃, h₄⟩ := runs_seq_iff.mp h₂
    have hd := say_spec h₃
    simp only [Except.map] at hdec l1
    refine ⟨.ok prepared.input, l1, ?_⟩
    cases hrep : Regula.Closed.decisionPrepared (.ok prepared) with
    | pass =>
      rw [hrep] at h₄ hdec
      dsimp only at h₄
      have hv : (Regula.Closed.decision (.ok prepared.input)).verdict = .pass := by
        rw [← hdec]; rfl
      rw [hv]
      obtain ⟨t₅, t₆, rwRes, rfl, h₅, h₆⟩ := runs_seq_iff.mp h₄
      have hpreSub : t₁.Sublist (prior ++ t₁ ++ t₃) :=
        (List.sublist_append_right prior t₁).trans (List.sublist_append_left _ t₃)
      obtain ⟨-, lsPre, -⟩ := hload hpreSub h₁
      obtain ⟨-, ⟨root, facts, roots, allow, hrootPre, hwitPre, hbrPre, hrcPre, hinpPre, hplanPre, hrepPre⟩, -⟩ :=
        lsPre dir prepared constants plan rfl
      have hpreAct : ∀ e ∈ prior ++ t₁ ++ t₃, e.acted? = none := by
        intro e he
        simp only [List.mem_append] at he
        rcases he with (he | he) | he
        · exact hprior_act e he
        · exact hloadAct e he
        · exact acted_of_saying (hd.1 e he)
      have hprePrep : Prep (prior ++ t₁ ++ t₃) := hprep hpr (quiet_of_saying hd.1)
      have hv1 : version = Regula.Closed.pinnedLean.1 := congrArg Prod.fst hpin
      have hv2 : commit = Regula.Closed.pinnedLean.2 := congrArg Prod.snd hpin
      have h5' : Runs (writeReceiptChecked receiptPath
          (ShardReceiptPayload route p dir facts prepared.input plan shard) : Attempt L E Unit).run t₅ rwRes := by
        simpa only [ShardReceiptPayload, ← hv1, ← hv2, ← hrcPre] using h₅
      have hwr := writeReceiptChecked_spec h5'
      cases rwRes with
      | ok u' =>
        cases u'
        rcases hwr with ⟨-, hwrOk⟩ | ⟨⟨_, hne⟩, -⟩
        · obtain ⟨hc, hend, hsay⟩ := finishShardOn_spec h₆
          refine ⟨prior ++ t₁ ++ t₃, t₅, t₆, dir, root, facts, roots, allow, prepared.input, plan,
            by simp [List.append_assoc], hprePrep, hpreAct, hsay, hwitPre, hrootPre, hbrPre,
            rfl, hinpPre, hplanPre, hrepPre, .inl ⟨hc, hwrOk, ?_, ?_⟩⟩
          · obtain ⟨pre, r, rfl, hn, hp⟩ := hend
            refine ⟨prior ++ (t₁ ++ (t₃ ++ (t₅ ++ pre))), r, by simp only [List.append_assoc]; rfl, hn, fun l hl => ?_⟩
            have hl' : l ∈ printed (prior ++ (t₁ ++ (t₃ ++ (t₅ ++ pre)))) := hl
            rw [printed_append, printed_append, printed_append, printed_append,
              hprior_line, printed_of_load honly h₁, receiptWriteOk_printed hwrOk] at hl'
            simp only [List.nil_append, List.mem_append] at hl'
            rcases hl' with hl' | hl'
            · exact hd.2 l hl'
            · exact hp l hl'
          · intro e he
            simp only [List.mem_append] at he
            rcases he with he | he | he | he | he
            · exact hprior_ok e he
            · exact hclean e he
            · exact details_not_failed hd e he
            · exact receiptWriteOk_clean hwrOk e he
            · exact not_failed_of_saying (hsay e he)
        · cases hne
      | error why =>
        rcases hwr with ⟨hne, -⟩ | ⟨-, hwrFail⟩
        · cases hne
        · obtain ⟨hc, hend, hsay⟩ := finishShard_spec h₆
          refine ⟨prior ++ t₁ ++ t₃, t₅, t₆, dir, root, facts, roots, allow, prepared.input, plan,
            by simp [List.append_assoc], hprePrep, hpreAct, hsay, hwitPre, hrootPre, hbrPre,
            rfl, hinpPre, hplanPre, hrepPre, .inr ⟨hc, hwrFail, ?_⟩⟩
          obtain ⟨pre, r, rfl, hn, hp⟩ := hend
          refine ⟨prior ++ (t₁ ++ (t₃ ++ (t₅ ++ pre))), r, by simp only [List.append_assoc]; rfl, hn, fun l hl => ?_⟩
          have hl' : l ∈ printed (prior ++ (t₁ ++ (t₃ ++ (t₅ ++ pre)))) := hl
          rw [printed_append, printed_append, printed_append, printed_append,
            hprior_line, printed_of_load honly h₁, receiptWriteFailed_printed hwrFail] at hl'
          simp only [List.nil_append, List.mem_append] at hl'
          rcases hl' with hl' | hl'
          · exact hd.2 l hl'
          · exact hp l hl'
    | fail first rest =>
      rw [hrep] at h₄ hdec
      dsimp only at h₄
      have hv : (Regula.Closed.decision (.ok prepared.input)).verdict = .fail := by
        rw [← hdec]; rfl
      rw [hv]
      obtain ⟨hc, hend, hsay⟩ := finishShard_spec h₄
      refine ⟨hc, ?_, fun e he => ?_,
        by simpa [List.append_assoc] using hprep hpr ((quiet_of_saying hd.1).append (quiet_of_saying hsay))⟩
      · obtain ⟨pre, r, rfl, hn, hp⟩ := hend
        refine ⟨prior ++ (t₁ ++ (t₃ ++ pre)), r, by simp only [List.append_assoc]; rfl, hn, fun l hl => ?_⟩
        have hl' : l ∈ printed (prior ++ (t₁ ++ (t₃ ++ pre))) := hl
        rw [printed_append, printed_append, printed_append, hprior_line, printed_of_load honly h₁] at hl'
        simp only [List.nil_append, List.mem_append] at hl'
        rcases hl' with hl' | hl'
        · exact hd.2 l hl'
        · exact hp l hl'
      · simp only [List.mem_append] at he
        rcases he with he | he | he | he
        · exact hprior_act e he
        · exact hloadAct e he
        · exact acted_of_saying (hd.1 e he)
        · exact acted_of_saying (hsay e he)
    | incomplete why =>
      rw [hrep] at h₄ hdec
      dsimp only at h₄
      have hv : (Regula.Closed.decision (.ok prepared.input)).verdict = .incomplete := by
        rw [← hdec]; rfl
      rw [hv]
      obtain ⟨hc, hend, hsay⟩ := finishShard_spec h₄
      refine ⟨hc, ?_, fun e he => ?_,
        by simpa [List.append_assoc] using hprep hpr ((quiet_of_saying hd.1).append (quiet_of_saying hsay))⟩
      · obtain ⟨pre, r, rfl, hn, hp⟩ := hend
        refine ⟨prior ++ (t₁ ++ (t₃ ++ pre)), r, by simp only [List.append_assoc]; rfl, hn, fun l hl => ?_⟩
        have hl' : l ∈ printed (prior ++ (t₁ ++ (t₃ ++ pre))) := hl
        rw [printed_append, printed_append, printed_append, hprior_line, printed_of_load honly h₁] at hl'
        simp only [List.nil_append, List.mem_append] at hl'
        rcases hl' with hl' | hl'
        · exact hd.2 l hl'
        · exact hp l hl'
      · simp only [List.mem_append] at he
        rcases he with he | he | he | he
        · exact hprior_act e he
        · exact hloadAct e he
        · exact acted_of_saying (hd.1 e he)
        · exact acted_of_saying (hsay e he)

theorem runPlainShard_spec {version commit : String}
    (hpin : (version, commit) = Regula.Closed.pinnedLean)
    {p : Regula.Closed.Profile} {shard : Regula.ShardReceipt.ShardSpec} {receiptPath : FilePath}
    {t : List (Event L E)} {c : UInt32} {v}
    (h : Runs (runPlainShard version commit p shard receiptPath : Prog L E UInt32) t c) :
    PlainShardRun (⟨.leanVersion, v⟩ :: t) p shard receiptPath c := by
  unfold runPlainShard at h
  exact reportShard_spec PlainRoot PlainReason
    (fun subject root T => (⟨.realPath ".", .ok subject⟩ : Event L E) ∈ T ∧
      ∃ sysroot log, (⟨.loadWorkspace sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ T)
    PlainPreparation version commit hpin .proof (loadPlainShard p shard) [⟨.leanVersion, v⟩] t p shard receiptPath c
    (only_loadPlainShard p shard) (fun e he => by cases List.mem_singleton.mp he; rfl)
    (fun e he => by cases List.mem_singleton.mp he; exact id) rfl
    (fun ha hb => ha.appendQuiet hb)
    (fun {T t₁ b} hsub h₁ => loadPlainShard_spec (prior := [⟨.leanVersion, v⟩]) hsub (quiet_one trivial) h₁)
    h

theorem runProofShard_spec {version commit : String}
    (hpin : (version, commit) = Regula.Closed.pinnedLean)
    {p : Regula.Closed.Profile} {target : FilePath} {shard : Regula.ShardReceipt.ShardSpec}
    {receiptPath : FilePath} {t : List (Event L E)} {c : UInt32}
    (h : Runs (runProofShard version commit p target shard receiptPath : Prog L E UInt32) t c) :
    OutProofShardRun t target p shard receiptPath c := by
  unfold runProofShard at h
  exact reportShard_spec (OutProofRoot target) (OutProofReason target)
    (fun subject root T => (⟨.realPath target, .ok subject⟩ : Event L E) ∈ T ∧
      ∃ sysroot log err name code details,
        SysrootIs T sysroot ∧
        (⟨.symlinkMetadata (subject / "lakefile.lean"), .error err⟩ : Event L E) ∈ T ∧
        err = .noFileOrDirectory name code details ∧
        (⟨.loadRoot sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ T)
    (OutProofPreparation target) version commit hpin .outOfTreeProof (loadProofShard target p shard)
    [] t p shard receiptPath c
    (only_loadProofShard target p shard) (fun _ he => by cases he) (fun _ he => by cases he) rfl
    (fun ha hb => ha.appendQuiet hb)
    (fun {T t₁ b} hsub h₁ => loadProofShard_spec hsub h₁)
    h

theorem refusal_of_finish {why : String} {rest : List (Event L E)} {c : UInt32}
    (h : Runs (finishProof (.incomplete why) : Prog L E UInt32) rest c) :
    Refusal rest c := by
  obtain ⟨hc, hend, hsay⟩ := finishProof_spec h
  exact ⟨hc, hend, hsay⟩

theorem supportsLean_iff (v : String × String) :
    supportsLean v.1 v.2 = true ↔ v = Regula.Closed.pinnedLean := by
  obtain ⟨a, b⟩ := v
  simp [supportsLean]

theorem refusal_of {v} {why : String} {rest : List (Event L E)} {c : UInt32}
    (h : Runs (finishProof (.incomplete why) : Prog L E UInt32) rest c) :
    Refusal (⟨.leanVersion, v⟩ :: rest) c := by
  obtain ⟨hc, ⟨pre, r, he, hn, hp⟩, hsay⟩ := finishProof_spec h
  refine ⟨hc, ⟨⟨.leanVersion, v⟩ :: pre, r, by rw [he]; rfl, hn, fun l hl => ?_⟩, fun e he' => ?_⟩
  · exact hp l (by simpa [printed, Event.line?] using hl)
  · rcases List.mem_cons.mp he' with rfl | he'
    · rfl
    · exact hsay e he'

theorem profileOfRun_other {version commit : String} {a : List String}
    (hne : a ≠ []) (h : ∀ text, a ≠ [text]) :
    ∃ why, profileOfRun version commit a = .error why := by
  unfold profileOfRun
  split
  · exact ⟨_, rfl⟩
  · split
    · exact absurd rfl hne
    · exact absurd rfl (h _)
    · exact ⟨_, rfl⟩

theorem profileOfRun_nil {version commit : String}
    (hv : (version, commit) = Regula.Closed.pinnedLean) :
    profileOfRun version commit [] = .ok .standardLogical := by
  have hs : supportsLean version commit = true := (supportsLean_iff (version, commit)).mpr hv
  simp [profileOfRun, hs]

theorem profileOfRun_lean {version commit : String} {a : List String}
    (h : (version, commit) ≠ Regula.Closed.pinnedLean) :
    ∃ why, profileOfRun version commit a = .error why := by
  have hs : supportsLean version commit = false := by
    cases hx : supportsLean version commit with
    | false => rfl
    | true => exact absurd ((supportsLean_iff (version, commit)).mp hx) h
  exact ⟨_, by unfold profileOfRun; rw [ite_eq_left (by simp [hs])]⟩

theorem profileOfRun_text {version commit text : String}
    (h : Regula.Closed.Profile.ofSpelling? text = none) :
    ∃ why, profileOfRun version commit [text] = .error why := by
  unfold profileOfRun
  split
  · exact ⟨_, rfl⟩
  · simp only [h]
    exact ⟨_, rfl⟩

theorem profileOfRun_ok' {version commit text : String} {p : Regula.Closed.Profile}
    (hv : (version, commit) = Regula.Closed.pinnedLean)
    (h : Regula.Closed.Profile.ofSpelling? text = some p) :
    profileOfRun version commit [text] = .ok p := by
  have hs : supportsLean version commit = true := (supportsLean_iff (version, commit)).mpr hv
  simp [profileOfRun, hs, h]

theorem dispatch_ok_meets {version commit : String} {args : List String} {p : Regula.Closed.Profile}
    {t₂ : List (Event L E)} {c : UInt32}
    (hok : (version, commit) = Regula.Closed.pinnedLean → profileOfRun version commit args = .ok p)
    (h₃ : Runs (dispatch version commit args : Prog L E UInt32) t₂ c) :
    DispatchMeets p (⟨.leanVersion, (version, commit)⟩ :: t₂) c := by
  refine ⟨(version, commit), t₂, rfl, fun hv => ?_, fun hv => ?_⟩
  · unfold dispatch at h₃
    rw [hok hv] at h₃
    obtain ⟨t₄, t₅, rf, rfl, h₄, h₅⟩ := runs_bind_iff.mp h₃
    obtain rfl := runs_call_iff.mp h₄
    obtain ⟨t₆, t₇, rp, rfl, h₆, h₇⟩ := runs_bind_iff.mp h₅
    obtain rfl := runs_call_iff.mp h₆
    obtain ⟨t₈, t₉, rs, rfl, h₈, h₉⟩ := runs_bind_iff.mp h₇
    obtain rfl := runs_call_iff.mp h₈
    obtain ⟨t₁₀, t₁₁, ro, rfl, h₁₀, h₁₁⟩ := runs_bind_iff.mp h₉
    obtain rfl := runs_call_iff.mp h₁₀
    refine ⟨(version, commit), rf, rp, rs, ro, t₁₁, by simp [List.cons_append, List.nil_append], ?_⟩
    cases rf with
    | some dir =>
      cases rp with
      | some _ => exact refusal_of_finish h₁₁
      | none =>
        cases rs with
        | some _ => exact refusal_of_finish h₁₁
        | none =>
          cases ro with
          | some _ => exact refusal_of_finish h₁₁
          | none => exact runFull_spec h₁₁
    | none =>
      cases rs with
      | some raw =>
        cases ro with
        | none => exact refusal_of_finish h₁₁
        | some outPath =>
          dsimp only at h₁₁ ⊢
          cases hsp : Regula.ShardReceipt.parseShardSpec raw with
          | none =>
            rw [hsp] at h₁₁
            exact refusal_of_finish h₁₁
          | some shard =>
            rw [hsp] at h₁₁
            dsimp only at h₁₁ ⊢
            by_cases hemp : outPath.isEmpty = true
            · simp only [hemp, ↓reduceIte] at h₁₁ ⊢
              exact refusal_of_finish h₁₁
            · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h₁₁ ⊢
              cases rp with
              | none => exact runPlainShard_spec hv h₁₁
              | some dir => exact runProofShard_spec hv h₁₁
      | none =>
        cases ro with
        | some _ => exact refusal_of_finish h₁₁
        | none =>
          cases rp with
          | some dir => exact runProof_spec h₁₁
          | none => exact runPlain_spec h₁₁
  · obtain ⟨why, hw⟩ := profileOfRun_lean (a := args) hv
    unfold dispatch at h₃
    rw [hw] at h₃
    exact refusal_of h₃

theorem run_meets : RunMeets (Regula.Shell.run : List String → Prog L E UInt32) := by
  intro args t c h
  unfold Regula.Shell.run at h
  obtain ⟨t₁, t₂, v, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  obtain ⟨version, commit⟩ := v
  simp only [List.cons_append, List.nil_append]
  have h₃ : Runs (dispatch version commit args : Prog L E UInt32) t₂ c := h₂
  have hrefuse : ∀ {a : List String} {why : String}, profileOfRun version commit a = .error why →
      Runs (dispatch version commit a : Prog L E UInt32) t₂ c →
      Refusal (⟨.leanVersion, (version, commit)⟩ :: t₂) c := by
    intro a why he hr
    unfold dispatch at hr
    rw [he] at hr
    exact refusal_of hr
  match args, h₃ with
  | [], h₃ =>
    exact dispatch_ok_meets (fun hv => profileOfRun_nil hv) h₃
  | [text], h₃ =>
    cases hp : Regula.Closed.Profile.ofSpelling? text with
    | none =>
      obtain ⟨why, hw⟩ := profileOfRun_text (version := version) (commit := commit) hp
      simp only [hp]
      exact hrefuse hw h₃
    | some p =>
      simp only [hp]
      exact dispatch_ok_meets (fun hv => profileOfRun_ok' hv hp) h₃
  | a :: b :: more, h₃ =>
    obtain ⟨why, hw⟩ := profileOfRun_other (version := version) (commit := commit) (a := a :: b :: more)
      (by simp) (by simp)
    exact hrefuse hw h₃

theorem dispatchMeets_subject {p : Regula.Closed.Profile} {t : List (Event L E)} {c : UInt32}
    (hm : DispatchMeets p t c) :
    Refusal t c ∨ ConflictingRefusal t c ∨ ∃ p v rest,
      (t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, none⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        PlainRun (⟨.leanVersion, v⟩ :: rest) p c) ∨
      (∃ dir, t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, some dir⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        OutProofRun rest (FilePath.mk dir) p c) ∨
      (∃ dir, t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, some dir⟩ :: ⟨.getEnv proofVariable, none⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        FullRun rest (FilePath.mk dir) p c) ∨
      (∃ raw outPath shard, Regula.ShardReceipt.parseShardSpec raw = some shard ∧ outPath.isEmpty = false ∧
        t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, none⟩ ::
          ⟨.getEnv shardVariable, some raw⟩ :: ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest ∧
        PlainShardRun (⟨.leanVersion, v⟩ :: rest) p shard (FilePath.mk outPath) c) ∨
      (∃ dir raw outPath shard, Regula.ShardReceipt.parseShardSpec raw = some shard ∧ outPath.isEmpty = false ∧
        t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, some dir⟩ ::
          ⟨.getEnv shardVariable, some raw⟩ :: ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest ∧
        OutProofShardRun rest (FilePath.mk dir) p shard (FilePath.mk outPath) c) := by
  obtain ⟨v, rest, ht, hrun, href⟩ := hm
  by_cases hv : v = Regula.Closed.pinnedLean
  · obtain ⟨v', rf, rp, rs, ro, rest', he, hf⟩ := hrun hv
    cases rf with
    | some dir =>
      cases rp with
      | some rpDir =>
        exact .inr (.inl ⟨v', some dir, some rpDir, rs, ro, rest', he, trivial, hf⟩)
      | none =>
        cases rs with
        | some rsVal =>
          exact .inr (.inl ⟨v', some dir, none, some rsVal, ro, rest', he, trivial, hf⟩)
        | none =>
          cases ro with
          | some roVal =>
            exact .inr (.inl ⟨v', some dir, none, none, some roVal, rest', he, trivial, hf⟩)
          | none =>
            exact .inr (.inr ⟨p, v', rest', .inr (.inr (.inl ⟨dir, he, hf⟩))⟩)
    | none =>
      cases rs with
      | some raw =>
        cases ro with
        | none =>
          exact .inr (.inl ⟨v', none, rp, some raw, none, rest', he, trivial, hf⟩)
        | some outPath =>
          dsimp only at hf
          cases hsp : Regula.ShardReceipt.parseShardSpec raw with
          | none =>
            rw [hsp] at hf
            exact .inr (.inl ⟨v', none, rp, some raw, some outPath, rest', he, .inl hsp, hf⟩)
          | some shard =>
            rw [hsp] at hf
            dsimp only at hf
            by_cases hemp : outPath.isEmpty = true
            · simp only [hemp, ↓reduceIte] at hf
              exact .inr (.inl ⟨v', none, rp, some raw, some outPath, rest', he, .inr hemp, hf⟩)
            · have hne : outPath.isEmpty = false := Bool.eq_false_iff.mpr hemp
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
              cases rp with
              | none =>
                exact .inr (.inr ⟨p, v', rest', .inr (.inr (.inr (.inl ⟨raw, outPath, shard, hsp, hne, he, hf⟩)))⟩)
              | some dir =>
                exact .inr (.inr ⟨p, v', rest', .inr (.inr (.inr (.inr ⟨dir, raw, outPath, shard, hsp, hne, he, hf⟩)))⟩)
      | none =>
        cases ro with
        | some roVal =>
          exact .inr (.inl ⟨v', none, rp, none, some roVal, rest', he, trivial, hf⟩)
        | none =>
          cases rp with
          | some dir =>
            exact .inr (.inr ⟨p, v', rest', .inr (.inl ⟨dir, he, hf⟩)⟩)
          | none =>
            exact .inr (.inr ⟨p, v', rest', .inl ⟨he, hf⟩⟩)
  · exact .inl (href hv)

theorem run_subject {args : List String} {t : List (Event L E)} {c : UInt32}
    (h : Runs (Regula.Shell.run args : Prog L E UInt32) t c) :
    Refusal t c ∨ ConflictingRefusal t c ∨ ∃ p v rest,
      (t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, none⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        PlainRun (⟨.leanVersion, v⟩ :: rest) p c) ∨
      (∃ dir, t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, some dir⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        OutProofRun rest (FilePath.mk dir) p c) ∨
      (∃ dir, t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, some dir⟩ :: ⟨.getEnv proofVariable, none⟩ ::
        ⟨.getEnv shardVariable, none⟩ :: ⟨.getEnv receiptOutVariable, none⟩ :: rest ∧
        FullRun rest (FilePath.mk dir) p c) ∨
      (∃ raw outPath shard, Regula.ShardReceipt.parseShardSpec raw = some shard ∧ outPath.isEmpty = false ∧
        t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, none⟩ ::
          ⟨.getEnv shardVariable, some raw⟩ :: ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest ∧
        PlainShardRun (⟨.leanVersion, v⟩ :: rest) p shard (FilePath.mk outPath) c) ∨
      (∃ dir raw outPath shard, Regula.ShardReceipt.parseShardSpec raw = some shard ∧ outPath.isEmpty = false ∧
        t = ⟨.leanVersion, v⟩ :: ⟨.getEnv fullVariable, none⟩ :: ⟨.getEnv proofVariable, some dir⟩ ::
          ⟨.getEnv shardVariable, some raw⟩ :: ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest ∧
        OutProofShardRun rest (FilePath.mk dir) p shard (FilePath.mk outPath) c) := by
  have hm := run_meets (L := L) (E := E) _ _ _ h
  match args, hm with
  | [], hm => exact dispatchMeets_subject hm
  | [text], hm =>
    simp only at hm
    cases hp : Regula.Closed.Profile.ofSpelling? text with
    | none =>
      rw [hp] at hm
      exact .inl hm
    | some p =>
      rw [hp] at hm
      exact dispatchMeets_subject hm
  | _ :: _ :: _, hm => exact .inl hm

theorem run_other {args : List String} (hne : args ≠ []) (ha : ∀ text, args ≠ [text])
    {t : List (Event L E)} {c : UInt32}
    (h : Runs (Regula.Shell.run args : Prog L E UInt32) t c) : Refusal t c := by
  have hm := run_meets (L := L) (E := E) _ _ _ h
  match args, hne, ha, hm with
  | [], hne, _, _ => exact absurd rfl hne
  | [text], _, ha, _ => exact absurd rfl (ha text)
  | _ :: _ :: _, _, _, hm => exact hm

theorem run_default_profile {t : List (Event L E)} {c : UInt32}
    (h : Runs (Regula.Shell.run [] : Prog L E UInt32) t c) :
    DispatchMeets .standardLogical t c :=
  run_meets (L := L) (E := E) [] t c h

theorem run_multi_arg_refused {a b : String} {more : List String}
    {t : List (Event L E)} {c : UInt32}
    (h : Runs (Regula.Shell.run (a :: b :: more) : Prog L E UInt32) t c) :
    Refusal t c :=
  run_meets (L := L) (E := E) (a :: b :: more) t c h

theorem run_unknown_arg_refused {text : String}
    (hnone : Regula.Closed.Profile.ofSpelling? text = none)
    {t : List (Event L E)} {c : UInt32}
    (h : Runs (Regula.Shell.run [text] : Prog L E UInt32) t c) :
    Refusal t c := by
  have hm := run_meets (L := L) (E := E) [text] t c h
  simpa [hnone] using hm

theorem plainRun_pass {t : List (Event L E)} {p : Regula.Closed.Profile} (h : PlainRun t p 0) :
    ∃ subject : FilePath, EndsWith t (Regula.Closed.Verdict.pass.proofLineOn subject.toString) ∧
      (⟨.realPath ".", .ok subject⟩ : Event L E) ∈ t ∧
      ∃ sysroot root log, (⟨.loadWorkspace sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ t ∧ PlainRoot t root subject := by
  obtain ⟨result, -, hc, he, -⟩ := h
  have hv : (Regula.Closed.decision result).verdict = .pass :=
    (Regula.Closed.Verdict.exitCode_eq_zero_iff _).mp hc.symm
  rw [hv] at he
  exact he

theorem outProofRun_pass {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile}
    (h : OutProofRun t dir p 0) :
    ∃ subject : FilePath, EndsWith t (Regula.Closed.Verdict.pass.proofLineOn subject.toString) ∧
      (⟨.realPath dir, .ok subject⟩ : Event L E) ∈ t ∧
      ∃ sysroot root log err name code details,
        SysrootIs t sysroot ∧
        (⟨.symlinkMetadata (subject / "lakefile.lean"), .error err⟩ : Event L E) ∈ t ∧
        err = .noFileOrDirectory name code details ∧
        (⟨.loadRoot sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ t ∧ OutProofRoot dir t root subject := by
  obtain ⟨result, -, hc, he, -⟩ := h
  have hv : (Regula.Closed.decision result).verdict = .pass :=
    (Regula.Closed.Verdict.exitCode_eq_zero_iff _).mp hc.symm
  rw [hv] at he
  exact he

theorem outProof_empty_refused {t : List (Event L E)} {p : Regula.Closed.Profile} {c : UInt32}
    (h : OutProofRun t (FilePath.mk "") p c) :
    c = 2 ∧ EndsWith t (Regula.Closed.Verdict.proofLine .incomplete) ∧ (∀ e ∈ t, e.acted? = none) := by
  obtain ⟨result, hl, hc, hend, hact, -⟩ := h
  rcases hl with ⟨root, _, -, -, -, ⟨⟨hne, -⟩, -⟩, -⟩ | ⟨hw, why, rfl⟩
  · exact absurd rfl hne
  · have hv : (Regula.Closed.decision (.error why)).verdict = .incomplete :=
      RegulaSpecification.Loader.decision_failed why
    rw [hv] at hc hend
    exact ⟨hc, hend, hact⟩

theorem outProof_both_vars_refused {w : List String → Prog L E UInt32}
    (hm : RunMeets w) {args : List String} {text : String} {p : Regula.Closed.Profile}
    (hargs : args = [text]) (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {t : List (Event L E)} {c : UInt32} (hr : Runs (w args) t c)
    {rfDir rpDir : String} {rs ro : Option String}
    (hboth : ∃ rest, t = ⟨.leanVersion, Regula.Closed.pinnedLean⟩ ::
      ⟨.getEnv fullVariable, some rfDir⟩ :: ⟨.getEnv proofVariable, some rpDir⟩ ::
      ⟨.getEnv shardVariable, rs⟩ :: ⟨.getEnv receiptOutVariable, ro⟩ :: rest) :
    c = 2 ∧ EndsWith t (Regula.Closed.Verdict.proofLine .incomplete) := by
  have hspec := hm args t c hr
  rw [hargs] at hspec
  dsimp only at hspec
  rw [hp] at hspec
  rcases hspec with ⟨v, rest0, hhead, hpin, _⟩
  obtain ⟨rest1, ht1⟩ := hboth
  rw [ht1] at hhead
  have hv : v = Regula.Closed.pinnedLean := by cases hhead; rfl
  obtain ⟨v', rf, rp, rs', ro', rest, ht2, hmatch⟩ := hpin hv
  rw [ht1] at ht2
  cases ht2
  rcases hmatch with ⟨hc, ⟨pre, resp, hrest, hnl, hdet⟩, hsay⟩
  refine ⟨hc, ?_⟩
  refine ⟨⟨.leanVersion, Regula.Closed.pinnedLean⟩ ::
    ⟨.getEnv fullVariable, some rfDir⟩ :: ⟨.getEnv proofVariable, some rpDir⟩ ::
    ⟨.getEnv shardVariable, rs⟩ :: ⟨.getEnv receiptOutVariable, ro⟩ :: pre, resp, ?_, hnl, ?_⟩
  · rw [ht1, hrest]
    rfl
  · intro l hl
    simp only [printed, List.filterMap_cons, Event.line?] at hl
    exact hdet l hl

private theorem dispatch_refusal_of_env {w : List String → Prog L E UInt32}
    (hm : RunMeets w) {text : String} {p : Regula.Closed.Profile}
    (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {rf rp rs ro : Option String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, rf⟩ ::
        ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, rs⟩ ::
        ⟨.getEnv receiptOutVariable, ro⟩ :: rest) c)
    (hconf : ConflictingEnv rf rp rs ro) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, rf⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, rs⟩ ::
      ⟨.getEnv receiptOutVariable, ro⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none := by
  have hspec := hm [text] _ c hr
  dsimp only at hspec
  rw [hp] at hspec
  rcases hspec with ⟨v, rest0, hhead, hpin, _⟩
  have hv : v = Regula.Closed.pinnedLean := by cases hhead; rfl
  obtain ⟨v', rf', rp', rs', ro', rest', ht2, hmatch⟩ := hpin hv
  cases ht2
  have href : Refusal rest c := by
    cases rf with
    | some _ =>
      cases rp with
      | some _ => exact hmatch
      | none =>
        cases rs with
        | some _ => exact hmatch
        | none =>
          cases ro with
          | some _ => exact hmatch
          | none => cases hconf
    | none =>
      cases rs with
      | some raw =>
        cases ro with
        | none => exact hmatch
        | some outPath =>
          dsimp only [ConflictingEnv] at hconf
          dsimp only at hmatch
          rcases hconf with hnone | hemp
          · rw [hnone] at hmatch; exact hmatch
          · cases hsp : Regula.ShardReceipt.parseShardSpec raw with
            | none => rw [hsp] at hmatch; exact hmatch
            | some shard => rw [hsp] at hmatch; simp only [hemp, ↓reduceIte] at hmatch; exact hmatch
      | none =>
        cases ro with
        | some _ => exact hmatch
        | none => cases hconf
  rcases href with ⟨hc, ⟨pre, resp, hrest, hnl, hdet⟩, hsay⟩
  refine ⟨hc, ⟨⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, rf⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, rs⟩ ::
      ⟨.getEnv receiptOutVariable, ro⟩ :: pre, resp, by rw [hrest]; rfl, hnl, fun l hl => ?_⟩,
    fun e he => acted_of_saying (hsay e he)⟩
  simp only [printed, List.filterMap_cons, Event.line?] at hl
  exact hdet l hl

theorem shard_full_conflict_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {dir shardRaw : String} {ro : Option String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some dir⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
        ⟨.getEnv receiptOutVariable, ro⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some dir⟩ ::
      ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
      ⟨.getEnv receiptOutVariable, ro⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr trivial

theorem receipt_full_conflict_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {dir outPath : String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some dir⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some dir⟩ ::
      ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
      ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr trivial

theorem shard_missing_receipt_var_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {rp : Option String} {shardRaw : String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
      ⟨.getEnv receiptOutVariable, none⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr trivial

theorem receipt_missing_shard_var_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {rp : Option String} {outPath : String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, none⟩ ::
      ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr trivial

theorem shard_malformed_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {rp : Option String} {badRaw outPath : String}
    (hbad : Regula.ShardReceipt.parseShardSpec badRaw = none) {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some badRaw⟩ ::
        ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some badRaw⟩ ::
      ⟨.getEnv receiptOutVariable, some outPath⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr (.inl hbad)

theorem shard_empty_receipt_refused {w : List String → Prog L E UInt32} (hm : RunMeets w)
    {text : String} {p : Regula.Closed.Profile} (hp : Regula.Closed.Profile.ofSpelling? text = some p)
    {rp : Option String} {shardRaw : String} {rest : List (Event L E)} {c : UInt32}
    (hr : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
        ⟨.getEnv receiptOutVariable, some ""⟩ :: rest) c) :
    c = 2 ∧ EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
      ⟨.getEnv proofVariable, rp⟩ :: ⟨.getEnv shardVariable, some shardRaw⟩ ::
      ⟨.getEnv receiptOutVariable, some ""⟩ :: rest) (Regula.Closed.Verdict.proofLine .incomplete) ∧
      ∀ e ∈ rest, e.acted? = none :=
  dispatch_refusal_of_env hm hp hr (.inr rfl)

theorem plainShardRun_pass {t : List (Event L E)} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec} {receiptPath : FilePath}
    (h : PlainShardRun t p shard receiptPath 0) :
    ∃ tPre tWrite tPost subject root f roots allow i plan,
      t = tPre ++ tWrite ++ tPost ∧
      PlainPreparation tPre ∧
      (∀ e ∈ tPre, e.acted? = none) ∧
      (∀ e ∈ tPost, e.isOnlySaying = true) ∧
      EndsWith t (Regula.Closed.Verdict.pass.shardLineOn shard.index shard.count subject.toString) ∧
      (⟨.realPath ".", .ok subject⟩ : Event L E) ∈ tPre ∧
      (∃ sysroot log, (⟨.loadWorkspace sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ tPre) ∧
      PlainRoot tPre root subject ∧
      BuildRead tPre root subject f roots allow ∧
      f.input roots p allow = .ok i ∧
      Regula.ReplayPartition.buildPlan (f.replayConstants i) = .ok plan ∧
      (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ tPre ∧
      ReceiptWriteOk receiptPath (ShardReceiptPayload .proof p subject f i plan shard) tWrite ∧
      (∀ e ∈ t, ¬ e.failed) := by
  obtain ⟨result, -, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass =>
    rw [hv] at hbody
    obtain ⟨tPre, tWrite, tPost, subject, root, f, roots, allow, i, plan, ht, hprep, hpreAct, hpostSay,
      hwit, hroot, hbr, _, hinp, hplan, hrep, hcase⟩ := hbody
    rcases hcase with ⟨-, hwrOk, hend, hok⟩ | ⟨hc, -⟩
    · exact ⟨tPre, tWrite, tPost, subject, root, f, roots, allow, i, plan, ht, hprep, hpreAct, hpostSay,
        hend, hwit.1, hwit.2, hroot, hbr, hinp, hplan, hrep, hwrOk, hok⟩
    · exact absurd hc (by decide)
  | fail =>
    rw [hv] at hbody
    exact absurd hbody.1 (by decide)
  | incomplete =>
    rw [hv] at hbody
    exact absurd hbody.1 (by decide)

theorem outProofShardRun_pass {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec} {receiptPath : FilePath}
    (h : OutProofShardRun t dir p shard receiptPath 0) :
    ∃ tPre tWrite tPost subject root f roots allow i plan,
      t = tPre ++ tWrite ++ tPost ∧
      OutProofPreparation dir tPre ∧
      (∀ e ∈ tPre, e.acted? = none) ∧
      (∀ e ∈ tPost, e.isOnlySaying = true) ∧
      EndsWith t (Regula.Closed.Verdict.pass.shardLineOn shard.index shard.count subject.toString) ∧
      (⟨.realPath dir, .ok subject⟩ : Event L E) ∈ tPre ∧
      (∃ sysroot log err name code details,
        SysrootIs tPre sysroot ∧
        (⟨.symlinkMetadata (subject / "lakefile.lean"), .error err⟩ : Event L E) ∈ tPre ∧
        err = .noFileOrDirectory name code details ∧
        (⟨.loadRoot sysroot subject, .ok (some root, log)⟩ : Event L E) ∈ tPre) ∧
      OutProofRoot dir tPre root subject ∧
      BuildRead tPre root subject f roots allow ∧
      f.input roots p allow = .ok i ∧
      Regula.ReplayPartition.buildPlan (f.replayConstants i) = .ok plan ∧
      (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ tPre ∧
      ReceiptWriteOk receiptPath (ShardReceiptPayload .outOfTreeProof p subject f i plan shard) tWrite ∧
      (∀ e ∈ t, ¬ e.failed) := by
  obtain ⟨result, -, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass =>
    rw [hv] at hbody
    obtain ⟨tPre, tWrite, tPost, subject, root, f, roots, allow, i, plan, ht, hprep, hpreAct, hpostSay,
      hwit, hroot, hbr, _, hinp, hplan, hrep, hcase⟩ := hbody
    rcases hcase with ⟨-, hwrOk, hend, hok⟩ | ⟨hc, -⟩
    · exact ⟨tPre, tWrite, tPost, subject, root, f, roots, allow, i, plan, ht, hprep, hpreAct, hpostSay,
        hend, hwit.1, hwit.2, hroot, hbr, hinp, hplan, hrep, hwrOk, hok⟩
    · exact absurd hc (by decide)
  | fail =>
    rw [hv] at hbody
    exact absurd hbody.1 (by decide)
  | incomplete =>
    rw [hv] at hbody
    exact absurd hbody.1 (by decide)

theorem shard_no_write_on_fail {RootPred : List (Event L E) → Root L → FilePath → Prop}
    {ReasonPred : List (Event L E) → Prop} {Witness : FilePath → Root L → List (Event L E) → Prop}
    {Prep : List (Event L E) → Prop} {route : Regula.ShardReceipt.ShardRoute}
    {t : List (Event L E)} {p : Regula.Closed.Profile} {shard : Regula.ShardReceipt.ShardSpec}
    {receiptPath : FilePath} (h : ShardRun RootPred ReasonPred Witness Prep route t p shard receiptPath 1) :
    ∀ e ∈ t, e.acted? = none := by
  obtain ⟨result, -, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass =>
    rw [hv] at hbody
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcase⟩ := hbody
    rcases hcase with ⟨hc, -⟩ | ⟨hc, -⟩ <;> exact absurd hc (by decide)
  | fail =>
    rw [hv] at hbody
    exact hbody.2.2.1
  | incomplete =>
    rw [hv] at hbody
    exact absurd hbody.1 (by decide)

theorem shard_at_most_one_act {RootPred : List (Event L E) → Root L → FilePath → Prop}
    {ReasonPred : List (Event L E) → Prop} {Witness : FilePath → Root L → List (Event L E) → Prop}
    {Prep : List (Event L E) → Prop} {route : Regula.ShardReceipt.ShardRoute}
    {t : List (Event L E)} {p : Regula.Closed.Profile} {shard : Regula.ShardReceipt.ShardSpec}
    {receiptPath : FilePath} {c : UInt32}
    (h : ShardRun RootPred ReasonPred Witness Prep route t p shard receiptPath c) :
    (treeActs t).length ≤ 1 ∧
    ∀ e ∈ t, e.acted?.isSome = true → ∃ text r, e = ⟨.writeFile receiptPath text, r⟩ := by
  have hnilOf {u : List (Event L E)} (hu : ∀ e ∈ u, e.acted? = none) : treeActs u = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [hu e he]
  obtain ⟨result, -, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass =>
    rw [hv] at hbody
    obtain ⟨tPre, tWrite, tPost, _, _, _, _, _, _, _, rfl, _, hpreAct, hpostSay,
      _, _, _, _, _, _, _, hcase⟩ := hbody
    have hpostAct : ∀ e ∈ tPost, e.acted? = none := fun e he => acted_of_saying (hpostSay e he)
    have hta : treeActs (tPre ++ tWrite ++ tPost) = treeActs tWrite := by
      rw [treeActs_append, treeActs_append, hnilOf hpreAct, hnilOf hpostAct]
      simp
    have hmem : ∀ e ∈ tPre ++ tWrite ++ tPost, e.acted?.isSome = true → e ∈ tWrite := by
      intro e he hact
      simp only [List.mem_append] at he
      rcases he with (he | he) | he
      · simp [hpreAct e he] at hact
      · exact he
      · simp [hpostAct e he] at hact
    rcases hcase with ⟨-, ⟨rmeta, _, rfl⟩, -⟩ | ⟨-, (⟨rmeta, _, rfl⟩ | ⟨rmeta, err, _, rfl⟩), -⟩
    · refine ⟨by rw [hta]; simp [treeActs, Event.acted?], fun e he hact => ?_⟩
      have hw := hmem e he hact
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp [Event.acted?] at hact
      · exact ⟨_, _, rfl⟩
    · refine ⟨by rw [hta]; simp [treeActs, Event.acted?], fun e he hact => ?_⟩
      have hw := hmem e he hact
      simp only [List.mem_singleton] at hw
      subst hw
      simp [Event.acted?] at hact
    · refine ⟨by rw [hta]; simp [treeActs, Event.acted?], fun e he hact => ?_⟩
      have hw := hmem e he hact
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simp [Event.acted?] at hact
      · exact ⟨_, _, rfl⟩
  | fail =>
    rw [hv] at hbody
    refine ⟨by rw [hnilOf hbody.2.2.1]; simp, fun e he hact => ?_⟩
    simp [hbody.2.2.1 e he] at hact
  | incomplete =>
    rw [hv] at hbody
    refine ⟨by rw [hnilOf hbody.2.2.1]; simp, fun e he hact => ?_⟩
    simp [hbody.2.2.1 e he] at hact

theorem shard_symlink_refused {receiptPath : FilePath} {text : String} {meta_ : IO.FS.Metadata}
    (hnonreg : meta_.type ≠ .file) {t : List (Event L E)} {b : Except String Unit}
    (h : Runs (writeReceiptChecked receiptPath text : Attempt L E Unit).run
      (⟨.symlinkMetadata receiptPath, .ok meta_⟩ :: t) b) :
    t = [] ∧ (∃ why, b = .error why) ∧ ∀ e ∈ (⟨.symlinkMetadata receiptPath, .ok meta_⟩ :: t), e.acted? = none := by
  have hnot : ¬ ReceiptMetaAllowed (.ok meta_) := by
    rintro (⟨_, _, _, h1⟩ | ⟨m, h1, h2⟩)
    · cases h1
    · cases h1; exact hnonreg h2
  rcases writeReceiptChecked_spec h with ⟨_, rmeta, hallow, htrace⟩ | ⟨herr, ⟨rmeta, _, htrace⟩ | ⟨rmeta, _, hallow, htrace⟩⟩
  · cases htrace; exact (hnot hallow).elim
  · cases htrace; exact ⟨rfl, herr, fun e he => by cases List.mem_singleton.mp he; rfl⟩
  · cases htrace; exact (hnot hallow).elim

theorem outProof_verdict_distinct_from_full (subject : String) (v : Regula.Closed.Verdict)
    (r : Regula.Language.Report) :
    "regula: proof verdict: ".toList <+: (v.proofLineOn subject).toList ∧
    ¬ ("regula: proof verdict: ".toList <+: (r.labelOn subject).toList) := by
  have ⟨hproof, hfull, hother⟩ := RegulaSpecification.Owner.verdicts_named
  simp only [String.isPrefixOf] at hproof hfull hother
  have hpl := RegulaSpecification.Owner.proof_verdict_lines
  have hfl := RegulaSpecification.Owner.full_gate_lines
  have hsubj := RegulaSpecification.Owner.pass_lines_name_subject subject
  have hdisj : ∀ {xs : List Char}, "regula: proof verdict: ".toList <+: xs →
      "regula: full verdict: ".toList <+: xs → False := by
    rintro xs ⟨a, ha⟩ ⟨b, hb⟩
    have htake := congrArg (List.take 22) (ha.trans hb.symm)
    rw [List.take_append_of_le_length (by decide), List.take_append_of_le_length (by decide)] at htake
    exact absurd htake (by decide)
  refine ⟨?_, ?_⟩
  · cases v with
    | pass =>
      have hp : Regula.Closed.Verdict.proofLineOn subject .pass =
          (Regula.Closed.Verdict.proofLine .pass ++ ", on ") ++ Regula.Closed.detailText subject := by
        rw [hsubj.1, ← hpl.1]
      rw [hp, String.toList_append, String.toList_append]
      exact ((String.startsWith_string_iff.mp (hproof .pass)).trans (List.prefix_append _ _)).trans
        (List.prefix_append _ _)
    | fail =>
      rw [hsubj.2.1]
      exact String.startsWith_string_iff.mp (hproof .fail)
    | incomplete =>
      rw [hsubj.2.2.1]
      exact String.startsWith_string_iff.mp (hproof .incomplete)
  · cases r with
    | full v' =>
      cases v' with
      | pass =>
        intro hpre
        have hl : Regula.Language.Report.labelOn subject (.full .pass) =
            (Regula.Language.Report.label (.full .pass) ++ ", on ") ++ Regula.Closed.detailText subject := by
          rw [hsubj.2.2.2.1, ← hfl.1]
        rw [hl, String.toList_append, String.toList_append] at hpre
        exact hdisj hpre (((String.startsWith_string_iff.mp (hfull .pass)).trans (List.prefix_append _ _)).trans
          (List.prefix_append _ _))
      | fail =>
        rw [hsubj.2.2.2.2.1]
        exact fun hpre => hdisj hpre (String.startsWith_string_iff.mp (hfull .fail))
      | incomplete =>
        rw [hsubj.2.2.2.2.2.1]
        exact fun hpre => hdisj hpre (String.startsWith_string_iff.mp (hfull .incomplete))
    | proofOnly =>
      rw [hsubj.2.2.2.2.2.2.1]
      exact String.startsWith_string_eq_false_iff.mp (hother .proofOnly (by simp)).1
    | refused =>
      rw [hsubj.2.2.2.2.2.2.2.1]
      exact String.startsWith_string_eq_false_iff.mp (hother .refused (by simp)).1
    | incomplete =>
      rw [hsubj.2.2.2.2.2.2.2.2]
      exact String.startsWith_string_eq_false_iff.mp (hother .incomplete (by simp)).1

end RegulaSpecification.Effects
