module

public import RegulaSpecification.Proofs.Standing
import all Regula.Language
import all Regula.Rules

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name Import)
open System (FilePath)
open Regula.Effect
open Regula.Language
open RegulaSpecification.Language
open RegulaSpecification.Loader

variable {L E : Type}

theorem loaded_pass {gave : List (Event L E) → Root L → FilePath → Prop} {why : List (Event L E) → Prop} {T : List (Event L E)}
    {p : Regula.Closed.Profile} {result : Except String Regula.Closed.Input} (hl : Loaded gave why T p result) (hv : (Regula.Closed.decision result).verdict = .pass) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      gave T root projectDir ∧ BuildRead T root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i, f.input roots p allow = .ok i ∧ (⟨.kernelReplay (f.replayConstants i), .ok ()⟩ : Event L E) ∈ T := by
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, hb, hrp⟩ | ⟨-, m, rfl⟩
  · obtain ⟨i, rfl, -⟩ := decision_pass hv
    cases hin : f.input roots p allow with
    | error m =>
      rw [hin] at hrp
      cases hrp
    | ok i' =>
      rw [hin] at hrp
      obtain ⟨r, hm, (⟨rfl, hr⟩ | ⟨-, m, hr⟩)⟩ := hrp
      · cases hr
        have hv' : (Regula.Closed.decision (f.input roots p allow)).verdict = .pass := by rw [hin]; exact hv
        obtain ⟨h1, -, -, h4, h5⟩ := pass_floor hv'
        exact ⟨root, projectDir, f, roots, allow, hg, hb, h4, h5, h1, _, hin, hm⟩
      · cases hr
  · cases hv

theorem plain_exit_zero {t : List (Event L E)} {p : Regula.Closed.Profile} (h : PlainRun t p 0) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      PlainRoot t root projectDir ∧ BuildRead t root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i, f.input roots p allow = .ok i ∧ (⟨.kernelReplay (f.replayConstants i), .ok ()⟩ : Event L E) ∈ t := by
  obtain ⟨result, hl, hc, -⟩ := h
  exact loaded_pass hl ((Regula.Closed.Verdict.exitCode_eq_zero_iff _).mp hc.symm)

theorem outProof_exit_zero {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile}
    (h : OutProofRun t dir p 0) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      OutProofRoot dir t root projectDir ∧ BuildRead t root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i, f.input roots p allow = .ok i ∧ (⟨.kernelReplay (f.replayConstants i), .ok ()⟩ : Event L E) ∈ t := by
  obtain ⟨result, hl, hc, -⟩ := h
  exact loaded_pass hl ((Regula.Closed.Verdict.exitCode_eq_zero_iff _).mp hc.symm)

theorem loadedShard_pass {gave : List (Event L E) → Root L → FilePath → Prop} {why : List (Event L E) → Prop}
    {shard : Regula.ShardReceipt.ShardSpec} {T : List (Event L E)}
    {p : Regula.Closed.Profile} {result : Except String Regula.Closed.Input}
    (hl : LoadedShard gave why shard T p result) (hv : (Regula.Closed.decision result).verdict = .pass) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      gave T root projectDir ∧ BuildRead T root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i plan, f.input roots p allow = .ok i ∧
        Regula.ReplayPartition.buildPlan (f.replayConstants i) = .ok plan ∧
        (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ T := by
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, hb, hrp⟩ | ⟨-, m, rfl⟩
  · obtain ⟨i, rfl, -⟩ := decision_pass hv
    cases hin : f.input roots p allow with
    | error m =>
      rw [hin] at hrp
      cases hrp
    | ok i' =>
      rw [hin] at hrp
      simp only [ReplayedShard] at hrp
      cases hplan : Regula.ReplayPartition.buildPlan (f.replayConstants i') with
      | error why =>
        rw [hplan] at hrp
        obtain ⟨msg, hmsg⟩ := hrp
        cases hmsg
      | ok plan =>
        rw [hplan] at hrp
        obtain ⟨r, hm, (⟨rfl, hr⟩ | ⟨-, m, hr⟩)⟩ := hrp
        · cases hr
          have hv' : (Regula.Closed.decision (f.input roots p allow)).verdict = .pass := by rw [hin]; exact hv
          obtain ⟨h1, -, -, h4, h5⟩ := pass_floor hv'
          exact ⟨root, projectDir, f, roots, allow, hg, hb, h4, h5, h1, _, plan, hin, hplan, hm⟩
        · cases hr
  · cases hv

theorem plainShard_exit_zero {t : List (Event L E)} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec} {receiptPath : FilePath}
    (h : PlainShardRun t p shard receiptPath 0) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      PlainRoot t root projectDir ∧ BuildRead t root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i plan, f.input roots p allow = .ok i ∧
        Regula.ReplayPartition.buildPlan (f.replayConstants i) = .ok plan ∧
        (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ t := by
  obtain ⟨result, hl, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass => exact loadedShard_pass hl hv
  | fail =>
    rw [hv] at hbody
    cases (Regula.Closed.Verdict.exitCode_eq_zero_iff .fail).mp hbody.1.symm
  | incomplete =>
    rw [hv] at hbody
    cases (Regula.Closed.Verdict.exitCode_eq_zero_iff .incomplete).mp hbody.1.symm

theorem outProofShard_exit_zero {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec} {receiptPath : FilePath}
    (h : OutProofShardRun t dir p shard receiptPath 0) :
    ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
      OutProofRoot dir t root projectDir ∧ BuildRead t root projectDir f roots allow ∧
      EnvForm f ∧ EnvFloor f p allow ∧ (∀ r ∈ roots, r ∈ f.claimed) ∧
      ∃ i plan, f.input roots p allow = .ok i ∧
        Regula.ReplayPartition.buildPlan (f.replayConstants i) = .ok plan ∧
        (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ t := by
  obtain ⟨result, hl, hbody⟩ := h
  cases hv : (Regula.Closed.decision result).verdict with
  | pass => exact loadedShard_pass hl hv
  | fail =>
    rw [hv] at hbody
    cases (Regula.Closed.Verdict.exitCode_eq_zero_iff .fail).mp hbody.1.symm
  | incomplete =>
    rw [hv] at hbody
    cases (Regula.Closed.Verdict.exitCode_eq_zero_iff .incomplete).mp hbody.1.symm

theorem full_exit_zero {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} (h : FullRun t dir p 0) :
    ∃ (tree : FilePath) (sysroot : String) (tRead tBuild tRules : List (Event L E)) (r : Reading), Inside r ∧
      Evidence tRead dir tree (written tRead) r ∧ (∀ e ∈ tRead, ¬ e.failed) ∧
      (∃ program lakeLib,
        ([⟨.lakeInstall sysroot, (program, lakeLib)⟩, ⟨.runLake program tree ["build", "--wfail"], .ok 0⟩] :
          List (Event L E)).Sublist tBuild) ∧
      ∃ (root : Root L) (projectDir : FilePath) (f : Regula.Load.Facts) (roots : List Name) (allow : List Regula.Closed.AllowEntry),
        TreeRoot sysroot dir tree tRules root projectDir ∧ BuildRead tRules root projectDir f roots allow ∧
        EnvForm f ∧ EnvFloor f p allow ∧
        ∃ i, f.input roots p allow = .ok i ∧ (⟨.kernelReplay (f.replayConstants i), .ok ()⟩ : Event L E) ∈ tRules := by
  rcases h with ⟨e, rest, -, hc, -⟩ | ⟨tree, tRead, tGate, r, last, -, -, -, o, report, hdec, hnf, hn, ha, hc, -⟩
  · exact absurd hc (by decide)
  · have hrep : report = .full .pass := (Report.exitCode_eq_zero_iff report).mp hc.symm
    subst hrep
    cases o with
    | refused => cases (hn (by simp)).2
    | proofOnly => cases (hn (by simp)).2
    | incomplete => cases (hn (by simp)).2
    | admitted =>
      obtain ⟨r', -, hi, hev, -⟩ := hdec.1 rfl
      obtain ⟨sysroot, tBuild, tRules, -, -, hb⟩ := ha rfl
      rcases hb.2.2.1 with ⟨program, lakeLib, result, -, hsub, hl, hrep⟩ | ⟨hrep, -⟩
      · have hv : (Regula.Closed.decision result).verdict = .pass := (Report.full.inj hrep).symm
        obtain ⟨root, projectDir, f, roots, allow, hg, hbr, h1, h2, -, hrep'⟩ := loaded_pass hl hv
        exact ⟨tree, sysroot, tRead, tBuild, tRules, r', hi, hev, hnf rfl, ⟨program, lakeLib, hsub⟩, root, projectDir, f,
          roots, allow, hg, hbr, h1, h2, hrep'⟩
      · cases hrep

structure LakeBehaviour (headers : List (Name × Array Import)) (root : Root L)
    (modules : List (Name × FilePath)) where
  Compiles : Name → FilePath → Prop
  h3 : ∀ m path, Compiles m path → Compiled headers root modules m path

theorem read_what_lake_compiles {t : List (Event L E)} {dir tree : FilePath} {held : List String → Option String} {r : Reading}
    (h : Evidence t dir tree held r) :
    ∃ (project real : FilePath) (sysroot : String) (root : Root L) (log : List String)
      (modules : List (Name × FilePath)) (headers : List (Name × Array Import)),
      (⟨.realPath dir, .ok project⟩ : Event L E) ∈ t ∧
      (⟨.loadRoot sysroot real, .ok (some root, log)⟩ : Event L E) ∈ t ∧
      DefaultModules t root root.defaultTargets modules ∧
      ∀ (B : LakeBehaviour headers root modules) m path, B.Compiles m path →
        ∃ f ∈ r.files, f.module = m ∧ ∃ imports mods text, ReadText t root project real f path imports mods text ∧
          held (parts path) = some text := by
  obtain ⟨project, real, hp, -, -, -, -, -, -, -, -, sysroot, root, log, modules, -, hl, hd, -, -, -, -, -, -, headers, -, -, -,
    hc, -⟩ := h
  refine ⟨project, real, sysroot, root, log, modules, headers, hp, hl, hd, fun B m path hb => ?_⟩
  obtain ⟨-, f, hf, hm, i, md, tx, -, hra, hst⟩ := hc m path (B.h3 m path hb)
  exact ⟨f, hf, hm, i, md, tx, hra, hst⟩

structure LakeSelection (t : List (Event L E)) (real : FilePath) where
  Takes : FilePath → Prop
  h5 : ∀ err path, (⟨.symlinkMetadata (real / "lakefile.lean"), .error err⟩ : Event L E) ∈ t →
    (∃ name code details, err = .noFileOrDirectory name code details) → Takes path → parts path = parts (real / "lakefile.toml")

theorem lakeSelection_model (real : FilePath) (err : IO.Error) :
    (∃ B : LakeSelection (L := L) (E := E) [] real, B.Takes (real / "lakefile.lean")) ∧
      ∃ B : LakeSelection (L := L) (E := E) [⟨.symlinkMetadata (real / "lakefile.lean"), .error err⟩] real, B.Takes (real / "lakefile.toml") :=
  ⟨⟨⟨(· = real / "lakefile.lean"), fun _ _ h => by cases h⟩, rfl⟩,
    ⟨(parts · = parts (real / "lakefile.toml")), fun _ _ _ _ h => h⟩, rfl⟩

theorem lake_takes_judged {t pre post : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32} (h : FullRun t dir p c) {e : Event L E}
    (ht : t = pre ++ e :: post) (he : e.consumesTree = true) (hone : OneRealPath t) :
    ∃ (tree real path : FilePath) (before suffix mid : List (Event L E)) (text : String) (table : Lake.Toml.Table),
      pre = (⟨.createTempDir, .ok tree⟩ :: (before ++ suffix)) ++ mid ∧ Quiet suffix ∧ (⟨.realPath tree, .ok real⟩ : Event L E) ∈ before ++ suffix ∧
      parts path = parts (real / "lakefile.toml") ∧ (⟨.readFile path, .ok text⟩ : Event L E) ∈ suffix ∧
      (⟨.parseToml (Lean.Parser.mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ before ++ suffix ∧
      ∀ B : LakeSelection pre real, ∀ taken, B.Takes taken → parts taken = parts path := by
  obtain ⟨tree, real, before, suffix, mid, err, path, text, table, hpre, hq, -, hreal, herr, hno, hp, hr, hpar⟩ := h.config_at_consumer ht he hone
  have hin {x : Event L E} (hx : x ∈ before ++ suffix) : x ∈ pre := by
    rw [hpre]
    simp only [List.mem_append, List.mem_cons]
    exact .inl (.inr (List.mem_append.mp hx))
  refine ⟨tree, real, path, before, suffix, mid, text, table, hpre, hq, hreal, hp, hr, hpar, fun B taken ht' => ?_⟩
  rw [hp]
  exact B.h5 err taken (hin (List.mem_append_right _ herr)) hno ht'

structure RealPathBehaviour (t : List (Event L E)) where
  Crosses : FilePath → Prop
  h4 : ∀ path real, (⟨.realPath path, .ok real⟩ : Event L E) ∈ t →
    Crosses path → parts real ≠ parts path

theorem realPathBehaviour_crossing (link target : FilePath) (hne : parts target ≠ parts link) :
    ∃ B : RealPathBehaviour (L := L) (E := E)
      [⟨.realPath link, .ok target⟩, ⟨.realPath target, .ok target⟩],
      B.Crosses link ∧ ¬ B.Crosses target := by
  have hpaths : target ≠ link := fun h => hne (congrArg parts h)
  refine ⟨⟨(· = link), ?_⟩, rfl, hpaths⟩
  intro path real hm hc
  subst path
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · cases h
    exact hne
  · have he := congrArg Event.op h
    have : link = target := by cases he; rfl
    exact (hpaths this.symm).elim

theorem read_no_link {t : List (Event L E)} {root : Root L} {project tree path : FilePath} {f : FileRead}
    {imports : Array Import} {mods : List Name} (B : RealPathBehaviour t)
    (h : ReadAs t root project tree f path imports mods) :
    ∃ (rel : List String) (real : FilePath), (⟨.realPath (under project rel), .ok real⟩ : Event L E) ∈ t ∧
      ¬ B.Crosses (under project rel) := by
  obtain ⟨_, rel, real, _, _, _, _, _, -, hr, -, hsub, -⟩ := h
  have observed := hsub.subset (by simp : (⟨.realPath (under project rel), .ok real⟩ : Event L E) ∈ _)
  exact ⟨rel, real, observed, fun hc => B.h4 _ _ observed hc hr⟩

end RegulaSpecification.Effects
