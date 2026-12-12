module

public import RegulaSpecification.Proofs.Program
import all Regula.Effect
import all Regula.Input
import all Regula.Language
import all Regula.Shell
import all Regula.Verdict

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name Syntax MessageLog)
open System (FilePath)
open Regula.Effect
open Regula.Language
open Regula.Shell
open RegulaSpecification.Language
open RegulaSpecification.Loader

variable {α : Type}

structure EnvModel (w : WitnessPaths) (env : Lean.Environment) (p : Regula.Closed.Profile) : Prop where
  floor : ∀ a : BuildAnswer, a.env = env → a.toolchainDir = w.toolchainDir → a.rootDir = w.rootLib →
    a.places.map (·.1) = env.header.moduleNames.toList → (∀ x ∈ a.places, x.2 = w.olean) →
    a.allowlist = [] → a.Floor [`Good] p

theorem floor_of_read {w : WitnessPaths} {env : Lean.Environment} {p : Regula.Closed.Profile} (hm : EnvModel w env p)
    {q : Prog Unit Unit α} {T : List (Event Unit Unit)} (hT : T.Sublist (traceWith (answers w env) q))
    {projectDir : FilePath} {a : BuildAnswer} {roots : List Name}
    (h : BuildAnswered T (witnessRoot w) projectDir a roots) :
    a.Floor roots p := by
  obtain ⟨hallow, modules, hd, rfl, hs, ht, hr, hn, hol⟩ := h
  have hall : a.allowlist = [] := by
    rcases hallow with ⟨_, _, _, -, ha⟩ | ⟨meta_, _, hm', -⟩
    · exact ha
    · cases resp_eq (hT.subset hm')
  have hmods := good_modules (DefaultModules.mono hT hd)
  subst hmods
  have henv : (Except.ok a.env : Except IO.Error Lean.Environment) = .ok env :=
    resp_eq (hT.subset hs)
  have he := Except.ok.inj henv
  exact hm.floor a he ht hr (by rw [hn, he]) (fun x hx =>
    Except.ok.inj (resp_eq (hT.subset (hol x hx)) : (Except.ok _ : Except IO.Error FilePath) = .ok _)) hall

theorem fullOwed_answers {w : WitnessPaths} {env : Lean.Environment} {p : Regula.Closed.Profile} (hm : EnvModel w env p)
    (q : Prog Unit Unit α) : FullOwed (traceWith (answers w env) q) w.project p := by
  have hrulesT : (rulesPhase (traceWith (answers w env) q)).Sublist (traceWith (answers w env) q) := by
    have h := ((traceWith (answers w env) q).reverse.takeWhile_sublist (p := fun e => !e.isBuild)).reverse
    rwa [List.reverse_reverse] at h
  have hreadT : (readPhase (traceWith (answers w env) q)) <:+: (traceWith (answers w env) q) :=
    List.IsInfix.trans (List.takeWhile_prefix _).isInfix (List.drop_suffix _ _).isInfix
  have htree : ∀ {tree rest}, traceWith (answers w env) q = ⟨.createTempDir, .ok tree⟩ :: rest → tree = w.tree := by
    intro tree rest he
    have hmem : (⟨.createTempDir, .ok tree⟩ : Event Unit Unit) ∈ traceWith (answers w env) q := by simp [he]
    exact Except.ok.inj (resp_eq hmem : (Except.ok _ : Except IO.Error FilePath) = .ok _)
  have hreal : ∀ {T : List (Event Unit Unit)}, T.Sublist (traceWith (answers w env) q) → ∀ {a b : FilePath},
      (⟨.realPath a, .ok b⟩ : Event Unit Unit) ∈ T → b = a := fun hs _ _ h =>
    Except.ok.inj (resp_eq (hs.subset h) : (Except.ok _ : Except IO.Error FilePath) = .ok _)
  have hrootOf : ∀ {sysroot dir tree root projectDir},
      TreeRoot sysroot dir tree (rulesPhase (traceWith (answers w env) q)) root projectDir →
      root = witnessRoot w := by
    rintro sysroot dir tree root projectDir ⟨real, log, -, h, -⟩
    have he : (Except.ok (some root, log) : Except String (Option (Root Unit) × List String)) =
        .ok (some (witnessRoot w), []) := resp_eq (hrulesT.subset h)
    have := Except.ok.inj he
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact this.1
  have hbuild : ∀ {root projectDir}, ¬ BuildFailed (rulesPhase (traceWith (answers w env) q)) root projectDir := by
    intro root projectDir hf
    cases hf with
    | allowlist ha =>
      rcases ha with ⟨e, hm', hne⟩ | ⟨_, hm', -⟩ | ⟨_, _, hm', -⟩ | ⟨_, _, _, hm', -⟩
      · cases resp_eq (hrulesT.subset hm')
        exact hne "" 0 "" rfl
      · cases resp_eq (hrulesT.subset hm')
      · cases resp_eq (hrulesT.subset hm')
      · cases resp_eq (hrulesT.subset hm')
    | library _ _ h => cases resp_eq (hrulesT.subset h)
    | «import» _ h => cases resp_eq (hrulesT.subset h)
    | search _ _ _ h => cases resp_eq (hrulesT.subset h)
  refine ⟨fun e he => ?_, fun tree rest o he => ?_, fun tree rest s he _ hr => ?_, fun tree rest s he _ hr => ?_,
    fun m e he => ?_, fun tree rest s root projectDir a roots he _ hg hb => ?_⟩
  · cases resp_eq he
  · obtain rfl := htree he
    exact fun hr => no_reason w env q o (Reason.mono hreadT hr)
  · have hok : ∀ {a : FilePath} {b : List String} {c : FilePath} {r : Except IO.Error UInt32},
        (⟨.runLake a c b, r⟩ : Event Unit Unit) ∈ traceWith (answers w env) q → r = .ok 0 := fun h => resp_eq h
    cases hr with
    | build _ h1 h2 => exact h2 (hok h1)
  · cases hr with
    | noTree h => cases resp_eq (hrulesT.subset h)
    | load _ h hf =>
      have hv := resp_eq (hrulesT.subset h)
      rcases hf with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx] at hv
        cases hv
      · rw [hx] at hv
        cases hv
    | noProject _ _ h => cases resp_eq (hrulesT.subset h)
    | build _ hf => exact hbuild hf
  · cases resp_eq (hrulesT.subset he)
  · obtain rfl := hrootOf hg
    exact floor_of_read hm hrulesT hb

theorem runs_full {L E : Type} (f : (o : Op L E) → Resp o) (dir : String) :
    Runs (Regula.Shell.run ["standard-logical"] : Prog L E UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some dir⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: traceWith f (runFull .standardLogical (FilePath.mk dir)))
      (valueWith f (runFull .standardLogical (FilePath.mk dir))) :=
  .ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (runs_with f _)))))

theorem runs_outProof {L E : Type} (f : (o : Op L E) → Resp o) (dir : String) :
    Runs (Regula.Shell.run ["standard-logical"] : Prog L E UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, some dir⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: traceWith f (runProof .standardLogical (FilePath.mk dir)))
      (valueWith f (runProof .standardLogical (FilePath.mk dir))) :=
  .ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (runs_with f _)))))

theorem runs_plain {L E : Type} (f : (o : Op L E) → Resp o) :
    Runs (Regula.Shell.run ["standard-logical"] : Prog L E UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: traceWith f (runPlain .standardLogical))
      (valueWith f (runPlain .standardLogical)) :=
  .ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (runs_with f _)))))

theorem full_model (w : WitnessPaths) (env : Lean.Environment) (hm : EnvModel w env .standardLogical) :
    ∃ rest, Runs (Regula.Shell.run ["standard-logical"] : Prog Unit Unit UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some w.project.toString⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) 0 ∧
      FullOwed rest (FilePath.mk w.project.toString) .standardLogical := by
  have hr := runs_full (answers w env) w.project.toString
  generalize hc : valueWith (answers w env) _ = c at hr
  have howed : FullOwed (traceWith (answers w env) (runFull .standardLogical (FilePath.mk w.project.toString)))
      (FilePath.mk w.project.toString) .standardLogical :=
    fullOwed_answers hm _
  have := (run_full_owed (p := .standardLogical) run_meets (by rfl) hr howed).1
  subst this
  exact ⟨_, hr, howed⟩

def answersRefused (w : WitnessPaths) (env : Lean.Environment) (m : IO.FS.Metadata) : (o : Op Unit Unit) → Resp o
  | .symlinkMetadata _ => .ok m
  | o => answers w env o

theorem answersRefused_healthy (w : WitnessPaths) (env : Lean.Environment) (m : IO.FS.Metadata) (o : Op Unit Unit) :
    ¬ Event.failed (⟨o, answersRefused w env m o⟩ : Event Unit Unit) := by
  cases o <;> first
    | exact id
    | (rintro ⟨x, hx⟩; cases hx; done)
    | (rintro ⟨x, hx, -⟩; cases hx; done)
    | (rintro (⟨x, hx⟩ | ⟨x, hx⟩) <;> cases hx; done)
    | exact fun hn => by cases hn
    | exact fun hn => hn rfl

theorem refused_model (w : WitnessPaths) (env : Lean.Environment) (m : IO.FS.Metadata) :
    ∃ rest c, Runs (Regula.Shell.run ["standard-logical"] : Prog Unit Unit UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, some w.project.toString⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) c ∧
      (∀ e ∈ rest, ¬ e.failed) ∧ c ≠ 0 := by
  have hr := runs_full (answersRefused w env m) w.project.toString
  refine ⟨_, _, hr, fun e he => ?_, fun h0 => ?_⟩
  · have := traceWith_answers he
    rw [this]
    exact answersRefused_healthy w env m e.op
  · rw [h0] at hr
    have hm := run_meets _ _ _ hr
    have hsp : Regula.Closed.Profile.ofSpelling? "standard-logical" = some .standardLogical := rfl
    simp only [hsp] at hm
    obtain ⟨v, rest', he, hrun, -⟩ := hm
    cases he
    obtain ⟨v', rf, rp, rs, ro, rest'', he', hf⟩ := hrun rfl
    cases he'
    simp only at hf
    rcases hf with ⟨e, rest, -, hc, -⟩ | ⟨tree, tRead, tGate, r, last, ht, -, -, o, report, hdec, -, hn, -, hc, -⟩
    · exact absurd hc (by decide)
    · have hrep : report = .full .pass := (Report.exitCode_eq_zero_iff report).mp hc.symm
      subst hrep
      cases o with
      | refused => cases (hn (by simp)).2
      | proofOnly => cases (hn (by simp)).2
      | incomplete => cases (hn (by simp)).2
      | admitted =>
        obtain ⟨r', -, -, hev, -⟩ := hdec.1 rfl
        obtain ⟨_, _, _, _, _, _, ⟨e, habs, -⟩, -⟩ := hev.places
        have hin : ∀ {x : Event Unit Unit}, x ∈ tRead → x ∈ traceWith (answersRefused w env m)
            (runFull .standardLogical (FilePath.mk w.project.toString)) := fun hx => by
          rw [ht]
          simp [hx]
        cases resp_eq (hin habs)

theorem plainOwed_answers {w : WitnessPaths} {env : Lean.Environment} {p : Regula.Closed.Profile} (hm : EnvModel w env p)
    (q : Prog Unit Unit α) : PlainOwed (traceWith (answers w env) q) p := by
  have hroot : ∀ {root projectDir}, PlainRoot (traceWith (answers w env) q) root projectDir → root = witnessRoot w := by
    rintro root projectDir ⟨_, log, _, -, h, -⟩
    have he : (Except.ok (some root, log) : Except String (Option (Root Unit) × List String)) =
        .ok (some (witnessRoot w), []) := resp_eq h
    have := Except.ok.inj he
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact this.1
  refine ⟨fun hr => ?_, fun m e he => ?_, fun root projectDir a roots hg hb => ?_⟩
  · cases hr with
    | noSysroot h => cases resp_eq h
    | noDirectory h => cases resp_eq h
    | load _ _ h hf =>
      have hv := resp_eq h
      rcases hf with ⟨x, hx⟩ | ⟨x, hx⟩
      · rw [hx] at hv
        cases hv
      · rw [hx] at hv
        cases hv
    | noSearchPath h => cases resp_eq h
    | @otherSearchPath s d root log lp _ _ h1 h3 hn =>
      have he : (Except.ok (some root, log) : Except String (Option (Root Unit) × List String)) =
          .ok (some (witnessRoot w), []) := resp_eq h1
      have hx := Except.ok.inj he
      simp only [Prod.mk.injEq, Option.some.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact hn ⟨_, rfl⟩
    | build _ hf =>
      cases hf with
      | allowlist ha =>
        rcases ha with ⟨e, hm', hne⟩ | ⟨_, hm', -⟩ | ⟨_, _, hm', -⟩ | ⟨_, _, _, hm', -⟩
        · cases resp_eq hm'
          exact hne "" 0 "" rfl
        · cases resp_eq hm'
        · cases resp_eq hm'
        · cases resp_eq hm'
      | library _ _ h => cases resp_eq h
      | «import» _ h => cases resp_eq h
      | search _ _ _ h => cases resp_eq h
  · cases resp_eq he
  · obtain rfl := hroot hg
    exact floor_of_read hm (List.Sublist.refl _) hb

theorem plain_model (w : WitnessPaths) (env : Lean.Environment) (hm : EnvModel w env .standardLogical) :
    ∃ rest, Runs (Regula.Shell.run ["standard-logical"] : Prog Unit Unit UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, none⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) 0 ∧
      PlainOwed (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: rest) .standardLogical := by
  have hr := runs_plain (answers w env)
  generalize hc : valueWith (answers w env) _ = c at hr
  have howed := plainOwed_answers hm (.ask .leanVersion fun _ => runPlain .standardLogical : Prog Unit Unit UInt32)
  have := (run_plain_owed (p := .standardLogical) run_meets (by rfl) hr howed).1
  subst this
  exact ⟨_, hr, howed⟩

def answersOutProof (w : WitnessPaths) (env : Lean.Environment) : (o : Op Unit Unit) → Resp o
  | .getEnv "LEAN_PATH" => none
  | o => answers w env o

theorem outProofOwed_answers {w : WitnessPaths} {env : Lean.Environment} {p : Regula.Closed.Profile}
    (hm : EnvModel w env p) (hne : w.project.toString ≠ "") (q : Prog Unit Unit α) :
    OutProofOwed (traceWith (answersOutProof w env) q) (FilePath.mk w.project.toString) p := by
  have hloaded : ∀ {root projectDir}, OutProofLoaded (FilePath.mk w.project.toString) (traceWith (answersOutProof w env) q) root projectDir →
      root = witnessRoot w := by
    rintro root projectDir ⟨-, sysroot, err, name, code, details, log, -, -, -, -, h⟩
    have he : (Except.ok (some root, log) : Except String (Option (Root Unit) × List String)) =
        .ok (some (witnessRoot w), []) := resp_eq h
    have := Except.ok.inj he
    simp only [Prod.mk.injEq, Option.some.injEq] at this
    exact this.1
  refine ⟨fun hr => ?_, fun m e he => ?_, fun root projectDir a roots hg hb => ?_⟩
  · cases hr with
    | emptyTarget he => exact hne he
    | noSysroot h => cases resp_eq h
    | noDirectory _ h => cases resp_eq h
    | configShadowed _ _ h => cases resp_eq h
    | leanConfig _ _ h hf =>
      have hv := resp_eq h
      rw [hv] at hf
      rcases hf with ⟨e', he', hn'⟩
      cases he'
      exact hn' "" 0 "" rfl
    | load _ _ _ _ _ h hf =>
      have hv := resp_eq h
      rcases hf with ⟨x, hx⟩ | ⟨x, hx⟩ <;> (rw [hx] at hv; cases hv)
    | emptyTargets hl he =>
      obtain rfl := hloaded hl
      cases he
    | notLibrary hl _ hf =>
      obtain rfl := hloaded hl
      simp [witnessRoot] at hf
    | build _ hf =>
      cases hf with
      | allowlist ha =>
        rcases ha with ⟨e, hm', hne'⟩ | ⟨_, hm', -⟩ | ⟨_, _, hm', -⟩ | ⟨_, _, _, hm', -⟩
        · cases resp_eq hm'
          exact hne' "" 0 "" rfl
        · cases resp_eq hm'
        · cases resp_eq hm'
        · cases resp_eq hm'
      | library _ _ h => cases resp_eq h
      | «import» _ h => cases resp_eq h
      | search _ _ _ h => cases resp_eq h
  · cases resp_eq he
  · obtain rfl := hloaded hg.1
    obtain ⟨hallow, modules, hd, rfl, hs, ht, hr, hn, hol⟩ := hb
    have hall : a.allowlist = [] := by
      rcases hallow with ⟨_, _, _, -, ha⟩ | ⟨meta_, _, hm', -⟩
      · exact ha
      · cases resp_eq hm'
    have hmods : modules = [(`Good, w.file)] := by
      have hdt : (witnessRoot w).defaultTargets = [`Good] := rfl
      rw [hdt] at hd
      cases hd with
      | lib hl hev hrest =>
        have he' : (Except.ok _ : Except IO.Error (Array (Name × FilePath))) = .ok #[(`Good, w.file)] := resp_eq hev
        cases Except.ok.inj he'
        cases hrest
        rfl
      | exe hl => cases hl
      | other hl => cases hl
    subst hmods
    have henv : (Except.ok a.env : Except IO.Error Lean.Environment) = .ok env :=
      resp_eq hs
    have he := Except.ok.inj henv
    exact hm.floor a he ht hr (by rw [hn, he]) (fun x hx =>
      Except.ok.inj (resp_eq (hol x hx) : (Except.ok _ : Except IO.Error FilePath) = .ok _)) hall

theorem outProof_model (w : WitnessPaths) (env : Lean.Environment) (hm : EnvModel w env .standardLogical)
    (hne : w.project.toString ≠ "") :
    ∃ rest, Runs (Regula.Shell.run ["standard-logical"] : Prog Unit Unit UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, some w.project.toString⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) 0 ∧
      OutProofOwed rest (FilePath.mk w.project.toString) .standardLogical := by
  have hr := runs_outProof (answersOutProof w env) w.project.toString
  generalize hc : valueWith (answersOutProof w env) _ = c at hr
  have howed := outProofOwed_answers hm hne (runProof .standardLogical (FilePath.mk w.project.toString))
  have := (run_outProof_owed (p := .standardLogical) run_meets (by rfl) hr howed).1
  subst this
  exact ⟨_, hr, howed⟩

theorem outProof_shadowed_model (w : WitnessPaths) (env : Lean.Environment) (m : IO.FS.Metadata) :
    ∃ rest c, Runs (Regula.Shell.run ["standard-logical"] : Prog Unit Unit UInt32)
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv fullVariable, none⟩ ::
        ⟨.getEnv proofVariable, some w.project.toString⟩ :: ⟨.getEnv shardVariable, none⟩ ::
        ⟨.getEnv receiptOutVariable, none⟩ :: rest) c ∧
      (∀ e ∈ rest, ¬ e.failed) ∧ c ≠ 0 := by
  have hr := runs_outProof (answersRefused w env m) w.project.toString
  refine ⟨_, _, hr, fun e he => ?_, fun h0 => ?_⟩
  · have := traceWith_answers he
    rw [this]
    exact answersRefused_healthy w env m e.op
  · rw [h0] at hr
    have hm := run_meets _ _ _ hr
    have hsp : Regula.Closed.Profile.ofSpelling? "standard-logical" = some .standardLogical := rfl
    simp only [hsp] at hm
    obtain ⟨v, rest', he, hrun, -⟩ := hm
    cases he
    obtain ⟨v', rf, rp, rs, ro, rest'', he', ho⟩ := hrun rfl
    cases he'
    obtain ⟨subject, _, _, sysroot, root, log, err, name, code, details, _, hmeta, -⟩ := outProofRun_pass ho
    have hin : (⟨.symlinkMetadata (subject / "lakefile.lean"), .error err⟩ : Event Unit Unit) ∈
        traceWith (answersRefused w env m) (runProof .standardLogical (FilePath.mk w.project.toString)) :=
      hmeta
    cases resp_eq hin

def misjudge {L E : Type} (_ : List String) : Prog L E UInt32 :=
  .ask .leanVersion fun _ =>
    .ask (.getEnv Regula.Shell.fullVariable) fun _ =>
      .ask (.getEnv Regula.Shell.proofVariable) fun _ =>
        .ask (.getEnv Regula.Shell.shardVariable) fun _ =>
          .ask (.getEnv Regula.Shell.receiptOutVariable) fun _ =>
            .ask (.getEnv "LEAN_SYSROOT") fun _ =>
              .ask (.println (Regula.Closed.Verdict.proofLine .incomplete)) fun _ => .done 2

theorem misjudge_fails {L E : Type} : ¬ RunMeets (misjudge : List String → Prog L E UInt32) := by
  intro hw
  have hr : Runs (misjudge ["standard-logical"] : Prog L E UInt32)
      [⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv Regula.Shell.fullVariable, none⟩,
        ⟨.getEnv Regula.Shell.proofVariable, none⟩, ⟨.getEnv Regula.Shell.shardVariable, none⟩,
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩, ⟨.getEnv "LEAN_SYSROOT", some ""⟩,
        ⟨.println (Regula.Closed.Verdict.proofLine .incomplete), .ok ()⟩] 2 :=
    .ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.ask _ _ _ (.done _)))))))
  have hm := hw _ _ _ hr
  have hsp : Regula.Closed.Profile.ofSpelling? "standard-logical" = some .standardLogical := rfl
  simp only [hsp] at hm
  obtain ⟨v, rest, he, hrun, -⟩ := hm
  cases he
  obtain ⟨v', rf, rp, rs, ro, rest, he', hf⟩ := hrun rfl
  cases he'
  obtain ⟨result, hl, -⟩ := hf
  have hno : ∀ {o : Op L E} {r : Resp o},
      (⟨o, r⟩ : Event L E) ∈ ([⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv "LEAN_SYSROOT", some ""⟩,
        ⟨.println (Regula.Closed.Verdict.proofLine .incomplete), .ok ()⟩] : List (Event L E)) →
      (o = .leanVersion ∨ o = .getEnv "LEAN_SYSROOT" ∨ o = .println (Regula.Closed.Verdict.proofLine .incomplete)) := by
    intro o r hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact .inl (congrArg Event.op hm)
    · exact .inr (.inl (congrArg Event.op hm))
    · exact .inr (.inr (congrArg Event.op hm))
  have hplain : ∀ root projectDir, ¬ PlainRoot ([⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv "LEAN_SYSROOT", some ""⟩,
      ⟨.println (Regula.Closed.Verdict.proofLine .incomplete), .ok ()⟩] : List (Event L E)) root projectDir := by
    rintro root projectDir ⟨s, l, lp, -, hload, -⟩
    rcases hno hload with h | h | h <;> cases h
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, -⟩ | ⟨hw', -⟩
  · exact hplain root projectDir hg
  · cases hw' with
    | noSysroot h =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h <;> cases h
    | noDirectory h => rcases hno h with h | h | h <;> cases h
    | load _ _ h _ => rcases hno h with h | h | h <;> cases h
    | noSearchPath h =>
      rcases hno h with h | h | h <;> first | cases h | (injection h with h; exact absurd h (by decide))
    | otherSearchPath _ _ h => rcases hno h with h | h | h <;> cases h
    | build h _ => exact hplain _ _ h

theorem outProof_emptyTarget_witness {L E : Type} (p : Regula.Closed.Profile) :
    ∃ t : List (Event L E), OutProofRun t (FilePath.mk "") p 2 := by
  let line := Regula.Closed.Verdict.proofLine .incomplete
  have hv : (Regula.Closed.decision (.error "empty")).verdict = .incomplete :=
    RegulaSpecification.Loader.decision_failed "empty"
  refine ⟨[⟨.println line, .ok ()⟩], .error "empty", .inr ⟨.emptyTarget rfl, "empty", rfl⟩,
    by rw [hv]; rfl, ?_, ?_, ?_, .inl ?_⟩
  · rw [hv]
    refine ⟨[], .ok (), rfl, by decide, ?_⟩
    intro l hl
    simp only [printed, List.filterMap_nil, List.flatMap_nil] at hl
    cases hl
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    rfl
  · intro h0
    cases h0
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact trivial

theorem outProof_noSysroot_witness {L E : Type} (p : Regula.Closed.Profile) :
    ∃ t : List (Event L E), OutProofRun t (FilePath.mk "pkg") p 2 := by
  let line := Regula.Closed.Verdict.proofLine .incomplete
  have hv : (Regula.Closed.decision (.error "missing")).verdict = .incomplete :=
    RegulaSpecification.Loader.decision_failed "missing"
  let t : List (Event L E) :=
    [⟨.getEnv "LEAN_SYSROOT", none⟩, ⟨.println line, .ok ()⟩]
  refine ⟨t, .error "missing", .inr ⟨.noSysroot (by simp [t]), "missing", rfl⟩,
    by rw [hv]; rfl, ?_, ?_, ?_, .inl ?_⟩
  · rw [hv]
    refine ⟨[⟨.getEnv "LEAN_SYSROOT", none⟩], .ok (), rfl, by decide, ?_⟩
    intro l hl
    simp only [printed, List.filterMap_cons, Event.line?, List.filterMap_nil,
      List.flatMap_nil] at hl
    cases hl
  · intro e he
    simp only [t, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  · intro h0
    cases h0
  · intro e he
    simp only [t, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact trivial

theorem unrelated_read_no_reason {L E : Type} {u dir treeDir : FilePath} {e : IO.Error} {o : Outcome}
    (h1 : u ≠ dir) (h2 : u ≠ treeDir) :
    ¬ Reason ([⟨.realPath u, .error e⟩] : List (Event L E)) dir treeDir o := by
  intro hr
  have hne {a : Op L E} {b : Resp a} (hm : (⟨a, b⟩ : Event L E) ∈ ([⟨.realPath u, .error e⟩] : List (Event L E))) :
      a = .realPath u := congrArg Event.op (List.mem_singleton.mp hm)
  have hok {p q : FilePath} (hm : (⟨.realPath p, .ok q⟩ : Event L E) ∈ ([⟨.realPath u, .error e⟩] : List (Event L E))) :
      False := by
    have h := List.mem_singleton.mp hm
    injection h with h4 h5
    injection h4 with h6
    subst h6
    cases h5
  have hsc {a b c d : FilePath} {r : Root L} {q : List (Name × FilePath)} :
      ¬ Scene ([⟨.realPath u, .error e⟩] : List (Event L E)) a b c d r q := fun x => hok x.project_real
  have htl {a b c : FilePath} {r : Root L} : ¬ TreeLoaded ([⟨.realPath u, .error e⟩] : List (Event L E)) a b c r :=
    fun x => hok x.1
  have htm {a : FilePath} {x : Lake.Toml.Table} : ¬ TomlRead ([⟨.realPath u, .error e⟩] : List (Event L E)) a x := by
    rintro ⟨_, _, h, -⟩
    exact hok h
  cases hr with
  | failed he hn _ =>
    rw [List.mem_singleton] at he
    subst he
    cases hn with
    | project => exact h1 rfl
    | tree => exact h2 rfl
    | tomlReal h => exact hok h
    | sourceReal h => exact hsc h
  | load hp _ => cases hne hp.event
  | toolchain h => exact hok h
  | toolchainFailed h => exact hok h
  | toolchainNotExact h => exact hok h
  | toolchainNoReal h => exact hok h
  | tomlNotExact h => exact hok h
  | notApart h => exact hok h
  | configNotInTree h => exact hok h
  | moduleNotInTree h => exact hsc h
  | moduleNotExact h => exact hsc h
  | leanConfig h => exact hok h
  | configShadowed h => exact hok h
  | key h => exact htm h
  | leancArg h => exact htm h
  | deep h => exact htm h
  | deepDependency h => exact htm h
  | dependency h => exact htm h
  | openDir h => exact htl h
  | openGlob h => exact htl h
  | notLibrary h => exact htl h
  | noClaim h => exact hsc h
  | targetName h => exact htl h
  | rootElsewhere h => exact hsc h
  | treeDiffers h => exact hsc h
  | twoTexts h => exact hsc h
  | moduleName h => exact hsc h
  | tooMany h => exact hsc h
  | mathlib h => exact hsc h
  | file h => exact hsc h

end RegulaSpecification.Effects
