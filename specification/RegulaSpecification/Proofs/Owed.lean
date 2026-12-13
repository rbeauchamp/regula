module

public import RegulaSpecification.Proofs.Floor
import all Regula.Input
import all Regula.Language
import all Regula.Verdict

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name Syntax Environment Import MessageLog)
open Lean.Parser (InputContext ModuleParserState mkInputContext)
open System (FilePath)
open Regula.Effect
open Regula.Language
open RegulaSpecification.Language
open RegulaSpecification.Loader

variable {L E : Type}

theorem PreparedLoad.event {t : List (Event L E)} {dir treeDir sysroot tree response}
    (h : PreparedLoad t dir treeDir sysroot tree response) :
    (⟨.loadRoot sysroot tree, response⟩ : Event L E) ∈ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
  exact hi.subset (by simp)

def readPhase (t : List (Event L E)) : List (Event L E) :=
  (t.drop 1).takeWhile fun e => !e.isBuild && !e.isImportForRules

def rulesPhase (t : List (Event L E)) : List (Event L E) :=
  (t.reverse.takeWhile fun e => !e.isBuild).reverse

theorem sublist_takeWhile_of_all {α : Type} {p : α → Bool} {a b : List α} (h : ∀ x ∈ a, p x = true) :
    a.Sublist ((a ++ b).takeWhile p) := by
  rw [List.takeWhile_append_of_pos h]
  exact List.sublist_append_left _ _

theorem readPhase_sublist {tRead rest : List (Event L E)} {x : Event L E}
    (h : ∀ e ∈ tRead, e.isBuild = false ∧ e.isImportForRules = false) :
    tRead.Sublist (readPhase (x :: tRead ++ rest)) := by
  refine sublist_takeWhile_of_all (p := fun e : Event L E => !e.isBuild && !e.isImportForRules) fun e he => ?_
  obtain ⟨h1, h2⟩ := h e he
  simp [h1, h2]

theorem readPhase_infix {tRead rest : List (Event L E)} {x : Event L E}
    (h : ∀ e ∈ tRead, e.isBuild = false ∧ e.isImportForRules = false) :
    tRead <:+: readPhase (x :: tRead ++ rest) := by
  have hall : ∀ e ∈ tRead, (!e.isBuild && !e.isImportForRules) = true := by
    intro e he
    obtain ⟨h1, h2⟩ := h e he
    simp [h1, h2]
  simpa [readPhase, List.takeWhile_append_of_pos hall] using
    (List.infix_append_left (l₁ := tRead)
      (l₂ := rest.takeWhile fun e => !e.isBuild && !e.isImportForRules))

theorem rulesPhase_sublist {pre tRules post : List (Event L E)} (h1 : ∀ e ∈ tRules, e.isBuild = false)
    (h2 : ∀ e ∈ post, e.isBuild = false) : tRules.Sublist (rulesPhase (pre ++ tRules ++ post)) := by
  have hall : ∀ e ∈ post.reverse ++ tRules.reverse, (!e.isBuild) = true := by
    intro e he
    simp only [List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · simp [h2 e he]
    · simp [h1 e he]
  have hrev : (pre ++ tRules ++ post).reverse = (post.reverse ++ tRules.reverse) ++ pre.reverse := by simp
  unfold rulesPhase
  rw [hrev, List.takeWhile_append_of_pos hall]
  have hs : tRules.reverse.Sublist
      (post.reverse ++ tRules.reverse ++ pre.reverse.takeWhile fun e => !e.isBuild) := by
    rw [List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  simp

section Mono

variable {T T' : List (Event L E)}

theorem DefaultModules.mono (hs : T.Sublist T') {root : Root L} {targets modules}
    (h : DefaultModules T root targets modules) : DefaultModules T' root targets modules := by
  induction h with
  | nil => exact .nil
  | lib hl he _ ih => exact .lib hl (hs.subset he) ih
  | exe hl hx _ ih => exact .exe hl hx ih
  | other hl hx _ ih => exact .other hl hx ih

theorem HeldByToolchain.mono (hs : T.Sublist T') {root : Root L} {n} (h : HeldByToolchain T root n) :
    HeldByToolchain T' root n := by
  obtain ⟨o, h1⟩ := h
  exact ⟨o, hs.subset h1⟩

theorem PreparedLoad.mono (hi : T <:+: T') {dir treeDir sysroot tree response}
    (h : PreparedLoad T dir treeDir sysroot tree response) : PreparedLoad T' dir treeDir sysroot tree response := by
  obtain ⟨project, text, toolchain, between, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨project, text, toolchain, between, hi.subset h1, hi.subset h2, hi.subset h3,
    hi.subset h4, hi.subset h5, h6, h7.trans hi, h8⟩

theorem TreeLoaded.mono (hi : T <:+: T') {dir treeDir tree : FilePath} {root : Root L}
    (h : TreeLoaded T dir treeDir tree root) : TreeLoaded T' dir treeDir tree root := by
  obtain ⟨h1, s, l, h2, h3, h4⟩ := h
  exact ⟨hi.subset h1, s, l, hi.subset h2, hi.subset h3, PreparedLoad.mono hi h4⟩

theorem Scene.mono (hi : T <:+: T') {dir treeDir project tree : FilePath} {root : Root L} {modules}
    (h : Scene T dir treeDir project tree root modules) : Scene T' dir treeDir project tree root modules :=
  ⟨hi.subset h.project_real, TreeLoaded.mono hi h.loaded, DefaultModules.mono hi.sublist h.default⟩

theorem SourceText.mono (hs : T.Sublist T') {project tree path : FilePath} {text}
    (h : SourceText T project tree path text) :
    SourceText T' project tree path text := by
  obtain ⟨r, h1, h2⟩ := h
  exact ⟨r, h1, hs.subset h2⟩

theorem HeaderOf.mono (hs : T.Sublist T') {project tree : FilePath} {root : Root L} {modules m imports}
    (h : HeaderOf T project tree root modules m imports) : HeaderOf T' project tree root modules m imports := by
  obtain ⟨p, x, a, b, c, h1, h2, h3⟩ := h
  exact ⟨p, x, a, b, c, h1, SourceText.mono hs h2, hs.subset h3⟩

theorem Named.mono (hs : T.Sublist T') {project tree : FilePath} {root : Root L} {modules m}
    (h : Named T project tree root modules m) : Named T' project tree root modules m := by
  induction h with
  | root hm => exact .root hm
  | imported _ hh hi ih => exact .imported ih (HeaderOf.mono hs hh) hi

theorem ReadText.mono (hs : T.Sublist T') {root : Root L} {project tree : FilePath} {f path imports mods text}
    (h : ReadText T root project tree f path imports mods text) : ReadText T' root project tree f path imports mods text := by
  obtain ⟨rel, real, state, messages, final, env, commands, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨rel, real, state, messages, final, env, commands, h1, h2, h3, h4.trans hs, hs.subset h5, h6,
    h7.trans hs, h8⟩

theorem ReadAs.mono (hs : T.Sublist T') {root : Root L} {project tree : FilePath} {f path imports mods}
    (h : ReadAs T root project tree f path imports mods) : ReadAs T' root project tree f path imports mods := by
  obtain ⟨text, h⟩ := h
  exact ⟨text, ReadText.mono hs h⟩

theorem Planned.mono (hs : T.Sublist T') {project tree : FilePath} {root : Root L} {modules path text}
    (h : Planned T project tree root modules path text) : Planned T' project tree root modules path text := by
  cases h with
  | toml h => exact .toml (hs.subset h)
  | toolchain => exact .toolchain
  | source h1 h2 h3 => exact .source (Named.mono hs h1) h2 (SourceText.mono hs h3)

theorem Needed.mono (hi : T <:+: T') {dir treeDir : FilePath} {o : Op L E}
    (h : Needed T dir treeDir o) : Needed T' dir treeDir o := by
  have m {e : Event L E} (he : e ∈ T) : e ∈ T' := hi.subset he
  cases h with
  | sysroot => exact .sysroot
  | project => exact .project
  | tree => exact .tree
  | leanConfig h => exact .leanConfig (m h)
  | tomlReal h => exact .tomlReal (m h)
  | tomlRead h => exact .tomlRead (m h)
  | tomlParse h1 h2 => exact .tomlParse (m h1) (m h2)
  | copyParent h1 h2 h3 => exact .copyParent (m h1) h2 h3
  | copyToml h1 h2 h3 => exact .copyToml (m h1) (m h2) (m h3)
  | copyToolchain h => exact .copyToolchain (m h)
  | library h1 h2 h3 => exact .library (TreeLoaded.mono hi h1) h2 h3
  | treeLeanConfig h => exact .treeLeanConfig (m h)
  | search h1 h2 h3 h4 => exact .search (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 h4
  | sourceReal h1 h2 h3 h4 => exact .sourceReal (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 h4
  | sourceRead h1 h2 h3 h4 => exact .sourceRead (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 h4
  | sourceParent h1 h2 h3 h4 => exact .sourceParent (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 h4
  | sourceWrite h1 h2 h3 h4 => exact .sourceWrite (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 (SourceText.mono hi.sublist h4)
  | sourceHeader h1 h2 h3 h4 => exact .sourceHeader (Scene.mono hi h1) (Named.mono hi.sublist h2) h3 (SourceText.mono hi.sublist h4)
  | parser h1 h2 =>
    exact .parser (Scene.mono hi h1) fun n hn =>
      ⟨Named.mono hi.sublist (h2 n hn).1, HeldByToolchain.mono hi.sublist (h2 n hn).2⟩

theorem TomlRead.mono (hs : T.Sublist T') {dir : FilePath} {table} (h : TomlRead T dir table) :
    TomlRead T' dir table := by
  obtain ⟨p, x, h1, h2, h3⟩ := h
  exact ⟨p, x, hs.subset h1, hs.subset h2, hs.subset h3⟩

theorem Reason.mono (hi : T <:+: T') {dir treeDir : FilePath} {o}
    (h : Reason T dir treeDir o) : Reason T' dir treeDir o := by
  have hs := hi.sublist
  have m {e : Event L E} (he : e ∈ T) : e ∈ T' := hi.subset he
  have sc {a b c d r q} := Scene.mono (L := L) (E := E) (dir := a) (treeDir := b) (project := c) (tree := d) (root := r)
    (modules := q) hi
  have nm {c d r q x} := Named.mono (L := L) (E := E) (project := c) (tree := d) (root := r) (modules := q) (m := x) hs
  have hd {c d r q x y} := HeaderOf.mono (L := L) (E := E) (project := c) (tree := d) (root := r) (modules := q)
    (m := x) (imports := y) hs
  have tl {d a b r} := TreeLoaded.mono (L := L) (E := E) (dir := d) (treeDir := a) (tree := b) (root := r) hi
  cases h with
  | failed h1 h2 h3 => exact .failed (m h1) (Needed.mono hi h2) h3
  | load h1 h2 => exact .load (PreparedLoad.mono hi h1) h2
  | toolchain h1 h2 h3 => exact .toolchain (m h1) (m h2) h3
  | toolchainFailed h1 h2 => exact .toolchainFailed (m h1) (m h2)
  | toolchainNotExact h1 h2 h3 => exact .toolchainNotExact (m h1) (m h2) h3
  | toolchainNoReal h1 h2 => exact .toolchainNoReal (m h1) (m h2)
  | tomlNotExact h1 h2 h3 => exact .tomlNotExact (m h1) (m h2) h3
  | notApart h1 h2 h3 => exact .notApart (m h1) (m h2) h3
  | configNotInTree h1 h2 h3 => exact .configNotInTree (m h1) h2 h3
  | moduleNotInTree h1 h2 h3 h4 => exact .moduleNotInTree (sc h1) (nm h2) h3 h4
  | moduleNotExact h1 h2 h3 h4 h5 h6 => exact .moduleNotExact (sc h1) (nm h2) h3 h4 (m h5) h6
  | leanConfig h1 h2 => exact .leanConfig (m h1) (m h2)
  | key h1 h2 h3 h4 => exact .key (TomlRead.mono hs h1) h2 h3 h4
  | leancArg h1 h2 h3 h4 => exact .leancArg (TomlRead.mono hs h1) h2 h3 h4
  | deep h1 h2 => exact .deep (TomlRead.mono hs h1) h2
  | deepDependency h1 h2 => exact .deepDependency (TomlRead.mono hs h1) h2
  | dependency h1 h2 h3 => exact .dependency (TomlRead.mono hs h1) h2 h3
  | openDir h1 h2 h3 => exact .openDir (tl h1) h2 h3
  | openGlob h1 h2 h3 h4 => exact .openGlob (tl h1) h2 h3 h4
  | notLibrary h1 h2 h3 => exact .notLibrary (tl h1) h2 h3
  | noClaim h1 => exact .noClaim (sc h1)
  | targetName h1 h2 h3 => exact .targetName (tl h1) h2 h3
  | rootElsewhere h1 h2 h3 => exact .rootElsewhere (sc h1) h2 h3
  | configShadowed h1 h2 => exact .configShadowed (m h1) (m h2)
  | treeDiffers h1 h2 h3 h4 => exact .treeDiffers (sc h1) (Planned.mono hs h2) (h3.trans hs) h4
  | twoTexts h1 h2 h3 h4 h5 => exact .twoTexts (sc h1) (Planned.mono hs h2) (Planned.mono hs h3) h4 h5
  | moduleName h1 h2 h3 => exact .moduleName (sc h1) (nm h2) h3
  | tooMany h1 h2 h3 h4 => exact .tooMany (sc h1) h2 (fun x hx => ⟨nm (h3 x hx).1, hd (h3 x hx).2⟩) h4
  | mathlib h1 h2 h3 => exact .mathlib (sc h1) (nm h2) h3
  | file h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .file (sc h1) (nm h2) h3 (ReadAs.mono hs h4) (fun x hx => hd (h5 x hx))
      (fun n hn => ⟨nm (h6 n hn).1, HeldByToolchain.mono hs (h6 n hn).2⟩) h7 h8 h9 h10

theorem AllowlistRead.mono (hs : T.Sublist T') {projectDir : FilePath} {allow}
    (h : AllowlistRead T projectDir allow) : AllowlistRead T' projectDir allow := by
  rcases h with ⟨name, code, details, h1, h2⟩ | ⟨meta_, text, j, h1, h2, h3, h4, h5⟩
  · exact .inl ⟨name, code, details, hs.subset h1, h2⟩
  · exact .inr ⟨meta_, text, j, hs.subset h1, h2, hs.subset h3, h4, h5⟩

theorem AllowlistFailed.mono (hs : T.Sublist T') {projectDir : FilePath}
    (h : AllowlistFailed T projectDir) : AllowlistFailed T' projectDir := by
  rcases h with ⟨e, h1, h2⟩ | ⟨meta_, h1, h2⟩ | ⟨meta_, e, h1, h2, h3⟩ | ⟨meta_, text, h1, h2, h3, h4⟩
  · exact .inl ⟨e, hs.subset h1, h2⟩
  · exact .inr (.inl ⟨meta_, hs.subset h1, h2⟩)
  · exact .inr (.inr (.inl ⟨meta_, e, hs.subset h1, h2, hs.subset h3⟩))
  · exact .inr (.inr (.inr ⟨meta_, text, hs.subset h1, h2, hs.subset h3, h4⟩))

theorem BuildFailed.mono (hs : T.Sublist T') {root : Root L} {projectDir : FilePath}
    (h : BuildFailed T root projectDir) : BuildFailed T' root projectDir := by
  cases h with
  | allowlist h1 => exact .allowlist (AllowlistFailed.mono hs h1)
  | library h1 h2 h3 => exact .library h1 h2 (hs.subset h3)
  | «import» h1 h2 => exact .import (DefaultModules.mono hs h1) (hs.subset h2)
  | search h1 h2 h3 h4 => exact .search (DefaultModules.mono hs h1) (hs.subset h2) h3 (hs.subset h4)

theorem TreeRoot.mono (hs : T.Sublist T') {sysroot dir tree projectDir} {root : Root L}
    (h : TreeRoot sysroot dir tree T root projectDir) :
    TreeRoot sysroot dir tree T' root projectDir := by
  obtain ⟨r, l, h1, h2, h3⟩ := h
  exact ⟨r, l, hs.subset h1, hs.subset h2, hs.subset h3⟩

theorem TreeReason.mono (hs : T.Sublist T') {sysroot dir tree} (h : TreeReason sysroot dir tree T) :
    TreeReason sysroot dir tree T' := by
  cases h with
  | noTree h1 => exact .noTree (hs.subset h1)
  | load h1 h2 h3 => exact .load (hs.subset h1) (hs.subset h2) h3
  | noProject h1 h2 h3 => exact .noProject (hs.subset h1) (hs.subset h2) (hs.subset h3)
  | build h1 h2 => exact .build (TreeRoot.mono hs h1) (BuildFailed.mono hs h2)

theorem BuildRejected.mono (hs : T.Sublist T') {sysroot tree} (h : BuildRejected sysroot tree T) :
    BuildRejected sysroot tree T' := by
  cases h with
  | build h1 h2 h3 => exact .build (hs.subset h1) (hs.subset h2) h3

theorem BuildRead.mono (hs : T.Sublist T') {root : Root L} {projectDir f roots allow}
    (h : BuildRead T root projectDir f roots allow) :
    BuildRead T' root projectDir f roots allow := by
  obtain ⟨ha, q, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨AllowlistRead.mono hs ha, q, DefaultModules.mono hs h1, h2, hs.subset h3, h4, h5, fun x hx => hs.subset (h6 x hx)⟩

end Mono

structure PlainOwed (t : List (Event L E)) (p : Regula.Closed.Profile) : Prop where
  noReason : ¬ PlainReason t
  replayed : ∀ m e, (⟨.kernelReplay m, .error e⟩ : Event L E) ∉ t
  floor : ∀ root projectDir a roots, PlainRoot t root projectDir → BuildAnswered t root projectDir a roots → a.Floor roots p

structure OutProofOwed (t : List (Event L E)) (dir : FilePath) (p : Regula.Closed.Profile) : Prop where
  noReason : ¬ OutProofReason dir t
  replayed : ∀ m e, (⟨.kernelReplay m, .error e⟩ : Event L E) ∉ t
  floor : ∀ root projectDir a roots, OutProofRoot dir t root projectDir → BuildAnswered t root projectDir a roots → a.Floor roots p

structure FullOwed (t : List (Event L E)) (dir : FilePath) (p : Regula.Closed.Profile) : Prop where
  tree : ∀ e, (⟨.createTempDir, .error e⟩ : Event L E) ∉ t
  admitted : ∀ tree rest o, t = ⟨.createTempDir, .ok tree⟩ :: rest → ¬ Reason (readPhase t) dir tree o
  built : ∀ tree rest sysroot, t = ⟨.createTempDir, .ok tree⟩ :: rest → SysrootIs (readPhase t) sysroot →
    ¬ BuildRejected sysroot tree t
  loaded : ∀ tree rest sysroot, t = ⟨.createTempDir, .ok tree⟩ :: rest → SysrootIs (readPhase t) sysroot →
    ¬ TreeReason sysroot dir tree (rulesPhase t)
  replayed : ∀ m e, (⟨.kernelReplay m, .error e⟩ : Event L E) ∉ rulesPhase t
  floor : ∀ tree rest sysroot root projectDir a roots, t = ⟨.createTempDir, .ok tree⟩ :: rest → SysrootIs (readPhase t) sysroot →
    TreeRoot sysroot dir tree (rulesPhase t) root projectDir → BuildAnswered (rulesPhase t) root projectDir a roots → a.Floor roots p

abbrev plainPass (subject : FilePath) : String :=
  Regula.Closed.Verdict.pass.proofLineOn subject.toString

abbrev fullPass (dir : FilePath) : String := (Report.full .pass).labelOn dir.toString

theorem replayed_eq {t : List (Event L E)} {f : Regula.Load.Facts} {x result : Except String Regula.Closed.Input}
    (hr : Replayed t f x result) (hok : ∀ m e, (⟨.kernelReplay m, .error e⟩ : Event L E) ∉ t) : result = x := by
  cases x with
  | error m => exact hr
  | ok i =>
    obtain ⟨r, hm, (⟨-, rfl⟩ | ⟨⟨e, rfl⟩, -⟩)⟩ := hr
    · rfl
    · exact absurd hm (hok _ e)

theorem plain_owed {t : List (Event L E)} {p : Regula.Closed.Profile} {c : UInt32} (h : PlainRun t p c)
    (owed : PlainOwed t p) : c = 0 ∧ ∃ subject, EndsWith t (plainPass subject) := by
  obtain ⟨result, hl, hc, he, -⟩ := h
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, hb, hrp⟩ | ⟨hw, -⟩
  · obtain rfl := replayed_eq hrp owed.replayed
    have hv := (pass_iff_answer f roots p allow).mpr (owed.floor root projectDir _ roots hg hb.answered)
    rw [hv] at hc he
    obtain ⟨subject, hend, -⟩ := he
    exact ⟨hc, subject, hend⟩
  · exact absurd hw owed.noReason

theorem outProof_owed {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : OutProofRun t dir p c) (owed : OutProofOwed t dir p) :
    c = 0 ∧ ∃ subject, EndsWith t (plainPass subject) := by
  obtain ⟨result, hl, hc, he, -⟩ := h
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, hb, hrp⟩ | ⟨hw, -⟩
  · obtain rfl := replayed_eq hrp owed.replayed
    have hv := (pass_iff_answer f roots p allow).mpr (owed.floor root projectDir _ roots hg hb.answered)
    rw [hv] at hc he
    obtain ⟨subject, hend, -⟩ := he
    exact ⟨hc, subject, hend⟩
  · exact absurd hw owed.noReason

theorem full_owed {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32} (h : FullRun t dir p c)
    (owed : FullOwed t dir p) : c = 0 ∧ EndsWith t (fullPass dir) := by
  rcases h with ⟨e, rest, ht, -⟩ | ⟨tree, tRead, tGate, r, last, ht, hq, hlast, o, report, hdec, -, hn, ha, hc, hend, -⟩
  · exact (owed.tree e (by rw [ht]; exact List.mem_cons_self ..)).elim
  · have htree : t = ⟨.createTempDir, .ok tree⟩ :: (tRead ++ tGate ++ ⟨.removeDirAll tree, r⟩ :: last) := by
      rw [ht]; simp
    have hread : tRead.Sublist (readPhase t) := by
      have := readPhase_sublist (x := ⟨.createTempDir, .ok tree⟩)
        (rest := tGate ++ ⟨.removeDirAll tree, r⟩ :: last) hq
      simpa [ht] using this
    have hadm : o = .admitted := by
      refine Classical.byContradiction fun hne => ?_
      have hri : tRead <:+: readPhase t := by
        simpa [ht, List.append_assoc] using (readPhase_infix
          (x := (⟨.createTempDir, .ok tree⟩ : Event L E))
          (rest := tGate ++ ⟨.removeDirAll tree, r⟩ :: last) hq)
      exact owed.admitted tree _ o htree (Reason.mono hri (hdec.2.1 hne))
    subst hadm
    obtain ⟨sysroot, tBuild, tRules, hs, rfl, hb⟩ := ha rfl
    have hsys : SysrootIs (readPhase t) sysroot := hread.subset hs
    have htb : tBuild.Sublist t := by
      rw [ht]
      simp only [List.cons_append, List.append_assoc]
      exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
        (List.sublist_cons_self _ _)
    have hrep : report = .full .pass := by
      rcases hb.2.2.1 with ⟨program, lakeLib, result, hnb, -, hl, rfl⟩ | ⟨-, -, hrej⟩
      · have hrules : tRules.Sublist (rulesPhase t) := by
          have hpost : ∀ e ∈ (⟨.removeDirAll tree, r⟩ :: last : List (Event L E)), e.isBuild = false := by
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · rfl
            · have := hlast e he
              obtain ⟨o', r'⟩ := e
              cases o' <;> first | rfl | cases this
          have := rulesPhase_sublist (pre := ⟨.createTempDir, .ok tree⟩ :: tRead ++ tBuild) hnb hpost
          simpa [ht, List.append_assoc] using this
        rcases hl with ⟨root, projectDir, f, roots, allow, hg, hbr, hrp⟩ | ⟨hw, -⟩
        · obtain rfl := replayed_eq hrp fun m e hm => owed.replayed m e (hrules.subset hm)
          rw [(pass_iff_answer f roots p allow).mpr (owed.floor tree _ sysroot root projectDir _ roots htree hsys
            (TreeRoot.mono hrules hg) (BuildRead.mono hrules hbr).answered)]
        · exact absurd (TreeReason.mono hrules hw) (owed.loaded tree _ sysroot htree hsys)
      · exact absurd (BuildRejected.mono htb hrej) (owed.built tree _ sysroot htree hsys)
    subst hrep
    exact ⟨hc, hend⟩

theorem run_plain_owed {w : List String → Prog L E UInt32} (hw : RunMeets w) {text : String} {p : Regula.Closed.Profile}
    (hp : text = p.spelling) {rest : List (Event L E)} {c : UInt32}
    (h : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv Regula.Shell.fullVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.proofVariable, none⟩ :: ⟨.getEnv Regula.Shell.shardVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩ :: rest) c)
    (owed : PlainOwed (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: rest) p) :
    c = 0 ∧ ∃ subject, EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: rest) (plainPass subject) := by
  have hsp : Regula.Closed.Profile.ofSpelling? text = some p := Regula.Closed.Profile.ofSpelling?_eq_some.mpr hp.symm
  have hm := hw _ _ _ h
  simp only [hsp] at hm
  obtain ⟨v, rest', he, hrun, -⟩ := hm
  cases he
  obtain ⟨v', rf, rp, rs, ro, rest'', he', hf⟩ := hrun rfl
  cases he'
  exact plain_owed hf owed

theorem run_plain_default_owed {w : List String → Prog L E UInt32} (hw : RunMeets w)
    {rest : List (Event L E)} {c : UInt32}
    (h : Runs (w [])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv Regula.Shell.fullVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.proofVariable, none⟩ :: ⟨.getEnv Regula.Shell.shardVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩ :: rest) c)
    (owed : PlainOwed (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: rest) .standardLogical) :
    c = 0 ∧ ∃ subject, EndsWith (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: rest) (plainPass subject) := by
  have hm := hw [] _ _ h
  obtain ⟨v, rest', he, hrun, -⟩ := hm
  cases he
  obtain ⟨v', rf, rp, rs, ro, rest'', he', hf⟩ := hrun rfl
  cases he'
  exact plain_owed hf owed

theorem run_outProof_owed {w : List String → Prog L E UInt32} (hw : RunMeets w) {text dir : String}
    {p : Regula.Closed.Profile} (hp : text = p.spelling) {rest : List (Event L E)} {c : UInt32}
    (h : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv Regula.Shell.fullVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.proofVariable, some dir⟩ :: ⟨.getEnv Regula.Shell.shardVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩ :: rest) c)
    (owed : OutProofOwed rest (FilePath.mk dir) p) :
    c = 0 ∧ ∃ subject, EndsWith rest (plainPass subject) := by
  have hsp : Regula.Closed.Profile.ofSpelling? text = some p := Regula.Closed.Profile.ofSpelling?_eq_some.mpr hp.symm
  have hm := hw _ _ _ h
  simp only [hsp] at hm
  obtain ⟨v, rest', he, hrun, -⟩ := hm
  cases he
  obtain ⟨v', rf, rp, rs, ro, rest'', he', hf⟩ := hrun rfl
  cases he'
  exact outProof_owed hf owed

theorem run_full_owed {w : List String → Prog L E UInt32} (hw : RunMeets w) {text dir : String}
    {p : Regula.Closed.Profile} (hp : text = p.spelling) {rest : List (Event L E)}
    {c : UInt32}
    (h : Runs (w [text])
      (⟨.leanVersion, Regula.Closed.pinnedLean⟩ :: ⟨.getEnv Regula.Shell.fullVariable, some dir⟩ ::
        ⟨.getEnv Regula.Shell.proofVariable, none⟩ :: ⟨.getEnv Regula.Shell.shardVariable, none⟩ ::
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩ :: rest) c)
    (owed : FullOwed rest (FilePath.mk dir) p) : c = 0 ∧ EndsWith rest (fullPass (FilePath.mk dir)) := by
  have hsp : Regula.Closed.Profile.ofSpelling? text = some p := Regula.Closed.Profile.ofSpelling?_eq_some.mpr hp.symm
  have hm := hw _ _ _ h
  simp only [hsp] at hm
  obtain ⟨v, rest', he, hrun, -⟩ := hm
  cases he
  obtain ⟨v', rf, rp, rs, ro, rest'', he', hf⟩ := hrun rfl
  cases he'
  exact full_owed hf owed

def manufacturer (name : String) (_ : List String) : Prog L E UInt32 :=
  .ask .leanVersion fun _ =>
    .ask (.getEnv Regula.Shell.fullVariable) fun _ =>
      .ask (.getEnv Regula.Shell.proofVariable) fun _ =>
        .ask (.getEnv Regula.Shell.shardVariable) fun _ =>
          .ask (.getEnv Regula.Shell.receiptOutVariable) fun _ =>
            .ask (.getEnv name) fun _ =>
              .ask (.println (Regula.Closed.Verdict.proofLine .incomplete)) fun _ => .done 2

theorem manufacturer_fails {name : String} (h1 : name ≠ "LEAN_SYSROOT") (h2 : name ≠ "LEAN_PATH") :
    ¬ RunMeets (manufacturer name : List String → Prog L E UInt32) := by
  intro hw
  have hr : Runs (manufacturer name ["standard-logical"] : Prog L E UInt32)
      [⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv Regula.Shell.fullVariable, none⟩,
        ⟨.getEnv Regula.Shell.proofVariable, none⟩, ⟨.getEnv Regula.Shell.shardVariable, none⟩,
        ⟨.getEnv Regula.Shell.receiptOutVariable, none⟩, ⟨.getEnv name, none⟩,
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
      (⟨o, r⟩ : Event L E) ∈ ([⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv name, none⟩,
        ⟨.println (Regula.Closed.Verdict.proofLine .incomplete), .ok ()⟩] : List (Event L E)) →
      (o = .leanVersion ∨ o = .getEnv name ∨ o = .println (Regula.Closed.Verdict.proofLine .incomplete)) := by
    intro o r hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · exact .inl (congrArg Event.op hm)
    · exact .inr (.inl (congrArg Event.op hm))
    · exact .inr (.inr (congrArg Event.op hm))
  have hplain : ∀ root projectDir, ¬ PlainRoot ([⟨.leanVersion, Regula.Closed.pinnedLean⟩, ⟨.getEnv name, none⟩,
      ⟨.println (Regula.Closed.Verdict.proofLine .incomplete), .ok ()⟩] : List (Event L E)) root projectDir := by
    rintro root projectDir ⟨s, l, lp, -, hload, -⟩
    rcases hno hload with h | h | h <;> cases h
  rcases hl with ⟨root, projectDir, f, roots, allow, hg, -⟩ | ⟨hw', -⟩
  · exact hplain root projectDir hg
  · cases hw' with
    | noSysroot h =>
      rcases hno h with h | h | h <;> first | (cases h; exact h1 rfl) | cases h
    | noDirectory h => rcases hno h with h | h | h <;> cases h
    | load _ _ h _ => rcases hno h with h | h | h <;> cases h
    | noSearchPath h =>
      rcases hno h with h | h | h <;> first | (cases h; exact h2 rfl) | cases h
    | otherSearchPath _ _ h => rcases hno h with h | h | h <;> cases h
    | build h _ => exact hplain _ _ h

theorem Evidence.mono {T T' : List (Event L E)} (hs : T.Sublist T') {dir treeDir : FilePath}
    {stands : List String → Option String} {r : Reading}
    (h : Evidence T dir treeDir stands r) : Evidence T' dir treeDir stands r := by
  obtain ⟨project, tree, hp, ht, hap, ⟨a1, a2, a3, a4, a5, a6, a7⟩,
    ⟨eabs, habs, hna⟩, ⟨text, real, table, hr1, hr2, hr3, hr4, hr5, hr6, hnd, hkeys, hleanc⟩, hpin, hc1, hc2, sysroot, root, log,
    modules, hsys, hload, hdef, hroots, hdirs, hglobs, htargets, hres, htwo, headers, held, hcount, hnodup, hcomp,
    hheld, hfiles, honly⟩ := h.places
  have m {e : Event L E} (he : e ∈ T) : e ∈ T' := hs.subset he
  refine ⟨project, tree, m hp, m ht, hap, 
    ⟨a1, a2, m a3, m a4, a5, a6, a7⟩, ⟨eabs, m habs, hna⟩,
    ⟨text, real, table, m hr1, hr2, hr3, m hr4, m hr5, hr6, hnd, hkeys, hleanc⟩, hpin, hc1, hc2, sysroot, root, log, modules,
    m hsys, m hload, DefaultModules.mono hs hdef, hroots, hdirs, hglobs, htargets, hres, htwo, headers, held, hcount,
    hnodup, ?_, fun n hn => HeldByToolchain.mono hs (hheld n hn), ?_, ?_⟩
  · intro n path hc
    obtain ⟨ho, f, hf, hmod, i, md, tx, hl, hra, hst'⟩ := hcomp n path hc
    exact ⟨ho, f, hf, hmod, i, md, tx, hl, ReadText.mono hs hra, hst'⟩
  · intro f hf
    obtain ⟨path, i, md, tx, h1, h2, hst', h3, h4, h5⟩ := hfiles f hf
    refine ⟨path, i, md, tx, h1, ReadText.mono hs h2, hst', h3, h4, fun x hx => ?_⟩
    obtain ⟨y1, y2, y3⟩ := h5 x hx
    refine ⟨?_, y2, y3⟩
    rcases y1 with y | ⟨z1, z2, z3⟩
    · exact .inl y
    · exact .inr ⟨z1, z2, HeldByToolchain.mono hs z3⟩
  · intro p v hv
    rcases honly p v hv with h' | h' | ⟨f, hf, path, i, md, h1, h2, h3⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨f, hf, path, i, md, h1, h2, ReadText.mono hs h3⟩)


end RegulaSpecification.Effects
