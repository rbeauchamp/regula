module

public import RegulaSpecification.Proofs.Preparation
public import RegulaSpecification.Proofs.Owed
public import RegulaSpecification.Proofs.Written
import all Regula.LanguageSet

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name)
open Lean.Parser (mkInputContext)
open System (FilePath)
open Regula.Effect
open Regula.Language
open RegulaSpecification.Language

variable {L E : Type}

def Event.consumesTree (e : Event L E) : Bool :=
  e.isBuild || e.isImportForRules

theorem keeps_of_no_mutation {e : Event L E} (h : match e.op with
    | .writeFile .. | .createDirAll _ | .createTempDir | .removeDirAll _ => False
    | _ => True) : e.keepsFiles := by
  obtain ⟨o, r⟩ := e
  cases o <;> first | trivial | exact h.elim

theorem prefix_of_not_mem {A B pre post : List (Event L E)} {e : Event L E} (h : A ++ B = pre ++ e :: post) (he : e ∉ A) :
    ∃ mid, pre = A ++ mid ∧ B = mid ++ e :: post := by
  induction A generalizing pre with
  | nil => exact ⟨pre, rfl, h⟩
  | cons a A ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) he
    | cons x pre' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨mid, rfl, hb⟩ := ih h' (fun hx => he (List.mem_cons_of_mem _ hx))
      exact ⟨mid, rfl, hb⟩

theorem split_before {G R mid post : List (Event L E)} {e : Event L E} (h : G ++ R = mid ++ e :: post) (he : e ∉ R) :
    ∃ rest, G = mid ++ e :: rest := by
  induction G generalizing mid with
  | nil =>
    simp only [List.nil_append] at h
    exact absurd (by rw [h]; simp) he
  | cons g G ih =>
    cases mid with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact ⟨G, by simp [h.1]⟩
    | cons m mid' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rest, hr⟩ := ih h.2
      exact ⟨rest, by simp [hr, h.1]⟩

theorem FullRun.gate_stands {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) :
    ∃ (tree : FilePath) (tRead tGate : List (Event L E)) (resp : Except IO.Error Unit) (last : List (Event L E)) (r : Reading),
      t = (⟨.createTempDir, .ok tree⟩ :: tRead) ++ (tGate ++ ⟨.removeDirAll tree, resp⟩ :: last) ∧
      (∃ mid rest, tGate = mid ++ e :: rest ∧ pre = (⟨.createTempDir, .ok tree⟩ :: tRead) ++ mid) ∧
      Inside r ∧ Evidence tRead dir tree (written tRead) r ∧ (∃ real, (⟨.realPath tree, .ok real⟩ : Event L E) ∈ tRead ∧ ReadBack tRead real) ∧
      (∀ x ∈ tRead, ¬ x.failed) ∧
      (∀ x ∈ tGate, x.keepsFiles) ∧
      ∀ u v, tGate = u ++ v → ∀ q, written ((⟨.createTempDir, .ok tree⟩ :: tRead) ++ u) q = written tRead q := by
  have hsay {x : Event L E} (hs : x.isOnlySaying = true) : x.consumesTree = false := by
    obtain ⟨o, r⟩ := x
    cases o <;> first | rfl | cases hs
  rcases h with ⟨err, rest, rfl, -, -, hs⟩ |
    ⟨tree, tRead, tGate, resp, last, rfl, hrd, hlast, o, report, hdec, hnf, hstop, hadm, -, -, -, -, -, -⟩
  ·
    exfalso
    have hmem : e ∈ (⟨.createTempDir, .error err⟩ :: rest : List (Event L E)) := by rw [ht]; simp
    rcases List.mem_cons.mp hmem with rfl | hmem
    · cases he
    · rw [hsay (hs e hmem)] at he
      cases he
  · have hnotRead : e ∉ (⟨.createTempDir, .ok tree⟩ :: tRead : List (Event L E)) := fun hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · cases he
      · have := hrd e hx
        simp [Event.consumesTree, this.1, this.2] at he
    have hnotLast : e ∉ (⟨.removeDirAll tree, resp⟩ :: last : List (Event L E)) := fun hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · cases he
      · rw [hsay (hlast e hx)] at he
        cases he
    have ht' : (⟨.createTempDir, .ok tree⟩ :: tRead) ++ (tGate ++ ⟨.removeDirAll tree, resp⟩ :: last) = pre ++ e :: post := by
      simpa [List.append_assoc] using ht
    obtain ⟨mid, hpre, hrest⟩ := prefix_of_not_mem ht' hnotRead
    obtain ⟨tail, htail⟩ := split_before hrest hnotLast
    by_cases ho : o = .admitted
    · subst ho
      obtain ⟨r, real, hi, hev, hreal, hback⟩ := hdec.1 rfl
      obtain ⟨sysroot, tBuild, tRules, -, hgate, hb⟩ := hadm rfl
      subst hgate
      have hkeep : ∀ x ∈ tBuild ++ tRules, x.keepsFiles := fun x hx => keeps_of_no_mutation (hb.no_mutation x hx)
      refine ⟨tree, tRead, tBuild ++ tRules, resp, last, r, by simp [List.append_assoc], ⟨mid, tail, htail, hpre⟩, hi, hev, ⟨real, hreal, hback⟩, hnf rfl,
        hkeep, fun u v hu q => ?_⟩
      have hku : ∀ x ∈ u, x.keepsFiles := fun x hx => hkeep x (by rw [hu]; exact List.mem_append_left _ hx)
      rw [written_append, leavesAs_nil_of_keeps hku]
      rfl
    · rw [(hstop ho).1] at htail
      simp at htail

theorem FullRun.at_consumer {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) :
    ∃ (tree : FilePath) (tRead mid : List (Event L E)) (r : Reading),
      pre = (⟨.createTempDir, .ok tree⟩ :: tRead) ++ mid ∧ (∀ x ∈ mid, x.keepsFiles) ∧ Inside r ∧
      Evidence tRead dir tree (written pre) r ∧ (∀ x ∈ tRead, ¬ x.failed) := by
  obtain ⟨tree, tRead, tGate, -, -, r, -, ⟨mid, rest, hgate, hpre⟩, hi, hev, -, hnf, hkeep, hstands⟩ := h.gate_stands ht he
  have hsame : (written pre : List String → Option String) = written tRead := by
    funext q
    rw [hpre]
    exact hstands mid (e :: rest) hgate q
  refine ⟨tree, tRead, mid, r, hpre, fun x hx => hkeep x (by rw [hgate]; exact List.mem_append_left _ hx), hi, ?_, hnf⟩
  rw [hsame]
  exact hev

theorem Evidence.judged {T : List (Event L E)} {dir treeDir : FilePath} {held : List String → Option String} {r : Reading}
    (h : Evidence T dir treeDir held r) {q : List String} {text : String} (hq : held q = some text) :
    (∃ table, (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ T) ∨ text = leanToolchain ∨
      ∃ f ∈ r.files, ∃ root project tree path imports mods, parts path = q ∧ ReadText T root project tree f path imports mods text := by
  obtain ⟨project, tree, -, -, -, -, -, ⟨t0, -, table, -, -, -, -, h5, h6, -, -, -⟩, hpin, -, -, -, root, -, modules, -, -, -, -, -, -,
    -, -, -, headers, -, -, -, -, -, -, honly⟩ := h.places
  rcases honly q text hq with rfl | rfl | ⟨f, hf, path, i, md, -, h1, h2⟩
  · have : t0 = text := Option.some.inj (h6.symm.trans hq)
    subst this
    exact .inl ⟨table, h5⟩
  · exact .inr (.inl (Option.some.inj (hq.symm.trans hpin)))
  · exact .inr (.inr ⟨f, hf, root, project, tree, path, i, md, h1, h2⟩)

def uncheckedCopy (source path parent : FilePath) (text : String) : List (Event L E) :=
  [⟨.readFile source, .ok text⟩, ⟨.createDirAll parent, .ok ()⟩, ⟨.writeFile path text, .ok ()⟩]

theorem moduleCopies_admits_uncheckedCopy {project tree path parent : FilePath} {root : Root L} {modules : List (Name × FilePath)}
    {prior body : List (Event L E)} {m : Name} {rel : List String} (text : String)
    (hc : ModuleCopies project tree root modules prior body)
    (hn : Named (prior ++ body) project tree root modules m)
    (hf : FileOfModule root modules m path)
    (hr : TreeRelative (parts tree) (parts path) rel)
    (hp : path.parent = some parent)
    (hparent : ∃ rel, TreeRelative (parts tree) (parts parent) rel) :
    ModuleCopies project tree root modules prior (body ++ uncheckedCopy (under project rel) path parent text) := by
  apply ModuleCopies.append hc
  apply ModuleCopies.observe (Or.inl (show QuietOp (.readFile (under project rel) : Op L E) from trivial))
  apply ModuleCopies.copy (Named.mono (List.sublist_append_left _ _) hn) hf
    (text := text) (complete := true) (rest := [])
    (step := [⟨.createDirAll parent, .ok ()⟩, ⟨.writeFile path text, .ok ()⟩])
  · exact ⟨rel, hr, by simp⟩
  · exact CopyStep.parentWritten ⟨rel, hr⟩ hp hparent
  · exact ModuleCopies.nil

theorem uncheckedCopy_fails {T : List (Event L E)} {dir treeDir source path parent : FilePath} {text : String} {r : Reading}
    (hpin : text ≠ leanToolchain)
    (hnotToml : ∀ table, (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∉ T ++ uncheckedCopy source path parent text)
    (hnotFile : ∀ name x, (⟨.parseHeader (mkInputContext text name), .ok x⟩ : Event L E) ∉ T ++ uncheckedCopy source path parent text) :
    ¬ Evidence (T ++ uncheckedCopy source path parent text) dir treeDir
      (written (T ++ uncheckedCopy source path parent text)) r := by
  intro hev
  have hq : written (T ++ uncheckedCopy (L := L) (E := E) source path parent text) (parts path) = some text := by
    have := written_last_write (T ++ [⟨.readFile source, .ok text⟩, ⟨.createDirAll parent, .ok ()⟩]) ([] : List (Event L E)) path text (.ok ())
      (fun _ _ => rfl)
    simpa [uncheckedCopy, List.append_assoc] using this
  rcases Evidence.judged hev hq with ⟨table, hm⟩ | h | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4, _⟩
  · exact hnotToml table hm
  · exact hpin h
  · exact hnotFile _ _ (h4.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

theorem FullRun.judged_at_consumer {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) {q : List String} {text : String} (hq : written pre q = some text) :
    (∃ table, (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ pre) ∨ text = leanToolchain ∨
      ∃ name x, (⟨.parseHeader (mkInputContext text name), .ok x⟩ : Event L E) ∈ pre := by
  obtain ⟨tree, tRead, mid, r, hpre, -, -, hev, -⟩ := h.at_consumer ht he
  have hsub : ∀ x ∈ tRead, x ∈ pre := fun x hx => by
    rw [hpre]
    simp [hx]
  rcases Evidence.judged hev hq with ⟨table, hm⟩ | hpin | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4, _⟩
  · exact .inl ⟨table, hsub _ hm⟩
  · exact .inr (.inl hpin)
  · exact .inr (.inr ⟨_, _, hsub _ (h4.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩)

theorem uncheckedCopy_build_fails {T post : List (Event L E)} {dir source path parent tree program cwd : FilePath} {text : String}
    {args : List String} {r : Except IO.Error UInt32} {p : Regula.Closed.Profile} {c : UInt32}
    (hpin : text ≠ leanToolchain)
    (hnotToml : ∀ table, (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∉ T ++ uncheckedCopy source path parent text)
    (hnotFile : ∀ name x, (⟨.parseHeader (mkInputContext text name), .ok x⟩ : Event L E) ∉ T ++ uncheckedCopy source path parent text) :
    ¬ FullRun ((⟨.createTempDir, .ok tree⟩ :: (T ++ uncheckedCopy source path parent text)) ++
      ⟨.runLake program cwd args, r⟩ :: post) dir p c := by
  intro h
  have hq : written (⟨.createTempDir, .ok tree⟩ :: (T ++ uncheckedCopy (L := L) (E := E) source path parent text)) (parts path) = some text := by
    have := written_last_write (⟨.createTempDir, .ok tree⟩ :: (T ++ [⟨.readFile source, .ok text⟩, ⟨.createDirAll parent, .ok ()⟩]))
      ([] : List (Event L E)) path text (.ok ()) (fun _ _ => rfl)
    simpa [uncheckedCopy, List.append_assoc] using this
  rcases FullRun.judged_at_consumer h rfl rfl hq with ⟨table, hm⟩ | hp | ⟨name, x, hm⟩
  · rcases List.mem_cons.mp hm with he | hm
    · cases congrArg Event.op he
    · exact hnotToml table hm
  · exact hpin hp
  · rcases List.mem_cons.mp hm with he | hm
    · cases congrArg Event.op he
    · exact hnotFile name x hm

theorem FullRun.answered_at_consumer {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) :
    ∃ (tree : FilePath) (before suffix mid : List (Event L E)),
      pre = (⟨.createTempDir, .ok tree⟩ :: (before ++ suffix)) ++ mid ∧ Quiet suffix ∧ (∀ x ∈ mid, x.keepsFiles) ∧
      (∀ path text r, (⟨.writeFile path text, r⟩ : Event L E) ∈ before ++ suffix → written pre (parts path) = some text →
        (⟨.readFile path, .ok text⟩ : Event L E) ∈ suffix) ∧
      ∃ real err, (⟨.realPath tree, .ok real⟩ : Event L E) ∈ before ++ suffix ∧
        (⟨.symlinkMetadata (real / "lakefile.lean"), .error err⟩ : Event L E) ∈ suffix ∧
        ∃ name code details, err = .noFileOrDirectory name code details := by
  obtain ⟨tree, tRead, tGate, -, -, r, -, ⟨mid, rest, hgate, hpre⟩, -, -, ⟨real, hreal, hback⟩, -, hkeep, hstands⟩ := h.gate_stands ht he
  obtain ⟨before, suffix, rfl, hq, hread, err, herr, hno⟩ := hback
  refine ⟨tree, before, suffix, mid, hpre, hq, fun x hx => hkeep x (by rw [hgate]; exact List.mem_append_left _ hx), ?_, real, err, hreal, herr, hno⟩
  intro path text r' hw hs
  refine hread path text r' hw ?_
  rw [← hs, hpre]
  exact (hstands mid (e :: rest) hgate _).symm

theorem written_some_write {t : List (Event L E)} {p : List String} {text : String} (h : written t p = some text) :
    ∃ path r, (⟨.writeFile path text, r⟩ : Event L E) ∈ t ∧ parts path = p := by
  have key : ∀ (l : List (Event L E)) (held : Option String), leavesFrom l p held = some text →
      held = some text ∨ ∃ path r, (⟨.writeFile path text, r⟩ : Event L E) ∈ l ∧ parts path = p := by
    intro l
    induction l with
    | nil => exact fun held h => .inl h
    | cons x xs ih =>
      intro held hl
      have hstep : leavesFrom xs p (x.leaves p held) = some text := hl
      rcases ih _ hstep with hx | ⟨path, r, hm, hp⟩
      · obtain ⟨o, resp⟩ := x
        cases o with
        | writeFile q body =>
          simp only [Event.leaves] at hx
          split at hx
          · rename_i hq
            obtain rfl := Option.some.inj hx
            exact .inr ⟨q, resp, List.mem_cons_self .., hq⟩
          · exact .inl hx
        | removeDirAll q =>
          simp only [Event.leaves] at hx
          split at hx
          · cases hx
          · exact .inl hx
        | _ => exact .inl hx
      · exact .inr ⟨path, r, List.mem_cons_of_mem _ hm, hp⟩
  rcases key t none h with hn | hw
  · cases hn
  · exact hw

def OneRealPath (t : List (Event L E)) : Prop :=
  ∀ (p a b : FilePath), (⟨.realPath p, .ok a⟩ : Event L E) ∈ t → (⟨.realPath p, .ok b⟩ : Event L E) ∈ t → a = b

theorem FullRun.config_at_consumer {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) (hone : OneRealPath t) :
    ∃ (tree real : FilePath) (before suffix mid : List (Event L E)) (err : IO.Error) (path : FilePath) (text : String) (table : Lake.Toml.Table),
      pre = (⟨.createTempDir, .ok tree⟩ :: (before ++ suffix)) ++ mid ∧ Quiet suffix ∧ (∀ x ∈ mid, x.keepsFiles) ∧
      (⟨.realPath tree, .ok real⟩ : Event L E) ∈ before ++ suffix ∧
      (⟨.symlinkMetadata (real / "lakefile.lean"), .error err⟩ : Event L E) ∈ suffix ∧
      (∃ name code details, err = .noFileOrDirectory name code details) ∧
      parts path = parts (real / "lakefile.toml") ∧ (⟨.readFile path, .ok text⟩ : Event L E) ∈ suffix ∧
      (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ before ++ suffix := by
  obtain ⟨tree, tRead, tGate, resp, last, r, hsplit, ⟨mid, rest, hgate, hpre⟩, -, hev, ⟨real, hreal, hback⟩, -, hkeep, -⟩ :=
    h.gate_stands ht he
  obtain ⟨before, suffix, rfl, hq, hread, err, herr, hno⟩ := hback
  obtain ⟨project, evTree, -, hevTree, -, -, -, ⟨text, _, table, -, -, -, -, h5, h6, -, -, -⟩, -⟩ := hev.places
  have hint {x : Event L E} (hx : x ∈ before ++ suffix) : x ∈ t := by
    rw [ht, hpre]
    simp only [List.mem_append, List.mem_cons]
    exact .inl (.inl (.inr (List.mem_append.mp hx)))
  obtain rfl : evTree = real := hone _ _ _ (hint hevTree) (hint hreal)
  obtain ⟨path, r', hw, hp⟩ := written_some_write h6
  have hr := hread path text r' hw (by rw [hp]; exact h6)
  exact ⟨tree, evTree, before, suffix, mid, err, path, text, table, hpre, hq,
    fun x hx => hkeep x (by rw [hgate]; exact List.mem_append_left _ hx), hreal, herr, hno, hp, hr, h5⟩

theorem act_after_readBack_fails {T : List (Event L E)} {e : Event L E} (hact : ¬ QuietOp e.op) {path : FilePath} {text : String}
    {r : Except IO.Error Unit} (hw : (⟨.writeFile path text, r⟩ : Event L E) ∈ T ++ [e])
    (hs : written (T ++ [e]) (parts path) = some text) {tree : FilePath} : ¬ ReadBack (T ++ [e]) tree := by
  rintro ⟨pre, suffix, hsplit, hq, hread, -⟩
  have hnil : suffix = [] := by
    rcases List.eq_nil_or_concat suffix with h | ⟨xs, x, rfl⟩
    · exact h
    · exfalso
      rw [List.concat_eq_append, ← List.append_assoc] at hsplit
      have hlast := (List.append_inj' hsplit (by simp)).2
      have : e = x := by simpa using hlast
      subst this
      exact hact (hq e (by simp))
  subst hnil
  cases hread path text r hw hs

theorem ReadBack.append_quiet {t after : List (Event L E)} {tree : FilePath} (h : ReadBack t tree) (hq : Quiet after)
    (hk : ∀ x ∈ after, x.keepsFiles) : ReadBack (t ++ after) tree := by
  obtain ⟨pre, suffix, rfl, hs, hread, err, herr, hno⟩ := h
  refine ⟨pre, suffix ++ after, by simp, ?_, ?_, err, List.mem_append_left _ herr, hno⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hs e he
    · exact hq e he
  · intro path text r hw hst
    have hin : (⟨.writeFile path text, r⟩ : Event L E) ∈ pre ++ suffix := by
      simp only [List.append_assoc, List.mem_append] at hw ⊢
      rcases hw with hw | hw | hw
      · exact .inl hw
      · exact .inr hw
      · exact absurd (hk _ hw) (fun h => h.elim)
    have hsame : written (pre ++ suffix ++ after) (parts path) = written (pre ++ suffix) (parts path) := by
      rw [written_append, leavesAs_nil_of_keeps hk]
      rfl
    exact List.mem_append_left _ (hread path text r hin (by rw [← hsame]; simpa [List.append_assoc] using hst))

theorem ReadBack.prepend_no_acts {a t : List (Event L E)} {tree : FilePath} (ha : ∀ e ∈ a, e.acted? = none) (h : ReadBack t tree) :
    ReadBack (a ++ t) tree := by
  obtain ⟨pre, suffix, rfl, hs, hread, err, herr, hno⟩ := h
  refine ⟨a ++ pre, suffix, by simp, hs, ?_, err, herr, hno⟩
  intro path text r hw hst
  have hin : (⟨.writeFile path text, r⟩ : Event L E) ∈ pre ++ suffix := by
    rcases List.mem_append.mp hw with hw | hw
    · cases ha _ hw
    · exact hw
  have hsame := written_after_no_acts (b := pre ++ suffix) ha (parts path)
  exact hread path text r hin (by rw [← hsame]; exact hst)

theorem judgedCopy_stands {T : List (Event L E)} {dir treeDir source path parent : FilePath} {text : String} {r : Reading}
    (hev : Evidence T dir treeDir (written T) r) (hq : written T (parts path) = some text) :
    Evidence (T ++ uncheckedCopy source path parent text) dir treeDir
      (written (T ++ uncheckedCopy source path parent text)) r := by
  have hsame : (written (T ++ uncheckedCopy (L := L) (E := E) source path parent text) : List String → Option String) = written T := by
    funext q
    rw [written_append]
    simp only [uncheckedCopy, leavesFrom, List.foldl_cons, List.foldl_nil, Event.leaves]
    by_cases hp : parts path = q
    · subst hp
      simp [hq]
    · simp [hp]
  rw [hsame]
  exact Evidence.mono (List.sublist_append_left _ _) hev

theorem rewritten_stands (a b c : List (Event L E)) (path : FilePath) (x y : String) (r₁ r₂ : Except IO.Error Unit)
    (hc : LeavesAs c []) :
    written (a ++ ⟨.writeFile path x, r₁⟩ :: b ++ ⟨.writeFile path y, r₂⟩ :: c) (parts path) = some y := by
  have := written_last_write (a ++ ⟨.writeFile path x, r₁⟩ :: b) c path y r₂ hc
  simpa [List.append_assoc] using this

theorem tomlStringList_mem {vs : List Lake.Toml.Value} {ss : List String}
    (h : TomlStringList vs ss) {x : Lake.Toml.Value} (hx : x ∈ vs) :
    ∃ r s, x = .string r s ∧ s ∈ ss := by
  induction h with
  | nil => cases hx
  | cons _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, _, rfl, List.mem_cons_self ..⟩
    · obtain ⟨r, s, rfl, hm⟩ := ih hx
      exact ⟨r, s, rfl, List.mem_cons_of_mem _ hm⟩

theorem Evidence.leancArgs_admitted {T : List (Event L E)} {dir treeDir : FilePath}
    {held : List String → Option String} {r : Reading}
    (hi : Inside r) (h : Evidence T dir treeDir held r) :
    ∃ text table,
      (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ T ∧
      ∀ k v, ValueAt .anonymous table k v →
        (k = `moreLeancArgs ∨ k = `lean_lib.moreLeancArgs) →
        ∃ r' xs, v = .array r' xs ∧
          ∀ x ∈ xs, ∃ r'' s, x = .string r'' s ∧ (s = "-ffp-contract=off" ∨ s = "-fno-fast-math") := by
  obtain ⟨_, _, -, -, -, -, -, ⟨text, _, table, -, -, -, -, hparse, -, -, -, hleanc⟩, -⟩ := h.places
  refine ⟨text, table, hparse, fun k v hv hk => ?_⟩
  have hkm : k ∈ leancArgKeys := by
    rcases hk with rfl | rfl <;> simp [leancArgKeys]
  obtain ⟨val, hmem, hrep⟩ := hleanc k v hv hkm
  have hadm := (hi.1.2.2.2.2.2 (k, val) hmem).2
  cases val with
  | nonStringArray => cases hadm
  | flags args =>
    obtain ⟨r', xs, rfl, hsl⟩ := hrep
    refine ⟨r', xs, rfl, fun x hx => ?_⟩
    obtain ⟨r'', s, rfl, hs⟩ := tomlStringList_mem hsl (Array.mem_toList_iff.mpr hx)
    have hallow : s ∈ leancArgs := hadm s hs
    simp only [leancArgs, List.mem_cons, List.not_mem_nil, or_false] at hallow
    exact ⟨r'', s, rfl, hallow⟩

theorem FullRun.leancArgs_at_consumer {t : List (Event L E)} {dir : FilePath} {p : Regula.Closed.Profile} {c : UInt32}
    (h : FullRun t dir p c) {pre post : List (Event L E)} {e : Event L E} (ht : t = pre ++ e :: post)
    (he : e.consumesTree = true) (hone : OneRealPath t) :
    ∃ (tree real : FilePath) (before suffix mid : List (Event L E)) (path : FilePath) (text : String) (table : Lake.Toml.Table),
      pre = (⟨.createTempDir, .ok tree⟩ :: (before ++ suffix)) ++ mid ∧ Quiet suffix ∧ (∀ x ∈ mid, x.keepsFiles) ∧
      parts path = parts (real / "lakefile.toml") ∧ (⟨.readFile path, .ok text⟩ : Event L E) ∈ suffix ∧
      (⟨.parseToml (mkInputContext text "lakefile.toml"), .ok table⟩ : Event L E) ∈ before ++ suffix ∧
      ∀ k v, ValueAt .anonymous table k v →
        (k = `moreLeancArgs ∨ k = `lean_lib.moreLeancArgs) →
        ∃ r' xs, v = .array r' xs ∧
          ∀ x ∈ xs, ∃ r'' s, x = .string r'' s ∧ (s = "-ffp-contract=off" ∨ s = "-fno-fast-math") := by
  obtain ⟨tree, tRead, tGate, resp, last, r, hsplit, ⟨mid, rest, hgate, hpre⟩, hi, hev, ⟨real, hreal, hback⟩, -, hkeep, -⟩ :=
    h.gate_stands ht he
  obtain ⟨before, suffix, rfl, hq, hread, -, -, -⟩ := hback
  obtain ⟨project, evTree, -, hevTree, -, -, -, ⟨text, _, table, -, -, -, -, h5, h6, -, -, hleanc⟩, -⟩ := hev.places
  have hint {x : Event L E} (hx : x ∈ before ++ suffix) : x ∈ t := by
    rw [ht, hpre]
    simp only [List.mem_append, List.mem_cons]
    exact .inl (.inl (.inr (List.mem_append.mp hx)))
  obtain rfl : evTree = real := hone _ _ _ (hint hevTree) (hint hreal)
  obtain ⟨path, r', hw, hp⟩ := written_some_write h6
  have hr := hread path text r' hw (by rw [hp]; exact h6)
  refine ⟨tree, evTree, before, suffix, mid, path, text, table, hpre, hq,
    fun x hx => hkeep x (by rw [hgate]; exact List.mem_append_left _ hx), hp, hr, h5, fun k v hv hk => ?_⟩
  have hkm : k ∈ leancArgKeys := by
    rcases hk with rfl | rfl <;> simp [leancArgKeys]
  obtain ⟨val, hmem, hrep⟩ := hleanc k v hv hkm
  have hadm := (hi.1.2.2.2.2.2 (k, val) hmem).2
  cases val with
  | nonStringArray => cases hadm
  | flags args =>
    obtain ⟨r₁, xs, rfl, hsl⟩ := hrep
    refine ⟨r₁, xs, rfl, fun x hx => ?_⟩
    obtain ⟨r₂, s, rfl, hs⟩ := tomlStringList_mem hsl (Array.mem_toList_iff.mpr hx)
    have hallow : s ∈ leancArgs := hadm s hs
    simp only [leancArgs, List.mem_cons, List.not_mem_nil, or_false] at hallow
    exact ⟨r₂, s, rfl, hallow⟩

end RegulaSpecification.Effects
