module

public import RegulaSpecification.Proofs.Reader
import all Regula.Load
import all Regula.Shell

@[expose] public section

namespace RegulaSpecification.Effects

open Lean (Name Environment)
open System (FilePath)
open Regula.Effect
open Regula.Reader
open Regula.Shell

variable {L E : Type}

theorem readModules_spec {root : Root L} {toolchainDir rootDir : FilePath} (names : List Name) {t : List (Event L E)}
    {b : Except String { ms : List Regula.Load.LoadedModule // ms.map (·.name) = names ∧
      ∀ m ∈ ms, m = Regula.Load.LoadedModule.ofPlace toolchainDir rootDir m.name m.olean }}
    (h : Runs (readModules root.leanPath toolchainDir rootDir names : Attempt L E _).run t b) :
    (∀ ms, b = .ok ms → (∀ m ∈ ms.1, (⟨.findOLean root.leanPath m.name, .ok m.olean⟩ : Event L E) ∈ t) ∧ Clean t) ∧
      ((∃ e, b = .error e) → ∃ m ∈ names, ∃ e, (⟨.findOLean root.leanPath m, .error e⟩ : Event L E) ∈ t) ∧ InputPreparation root t := by
  induction names generalizing t with
  | nil =>
    rw [readModules] at h
    obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h
    exact ⟨fun ms he => (by cases he; exact ⟨by simp, clean_nil⟩), fun ⟨e, he⟩ => (by cases he), fun e he => (by cases he)⟩
  | cons n rest ih =>
    rw [readModules] at h
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
    obtain ⟨r', h₃, rfl⟩ := runs_attempt_iff.mp h₁
    obtain rfl := runs_call_iff.mp h₃
    have hone {r} : InputPreparation root ([⟨.findOLean root.leanPath n, r⟩] : List (Event L E)) := by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact .inr rfl
    cases r' with
    | error e =>
      obtain ⟨rfl, rfl⟩ := h₂
      exact ⟨fun _ he => (by cases he), fun _ => ⟨n, List.mem_cons_self .., e, by simp⟩, by simpa using hone⟩
    | ok olean =>
      obtain ⟨t₃, t₄, r₃, rfl, h₄, h₅⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨i1, i2, i3⟩ := ih h₄
      have hprep : InputPreparation root (([⟨.findOLean root.leanPath n, .ok olean⟩] : List (Event L E)) ++ t₃) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hone x hx
        · exact i3 x hx
      cases r₃ with
      | error why =>
        obtain ⟨rfl, rfl⟩ := h₅
        obtain ⟨m, hm, e', he'⟩ := i2 ⟨why, rfl⟩
        exact ⟨fun _ he => (by cases he), fun _ => ⟨m, List.mem_cons_of_mem _ hm, e', by simp [he']⟩, by simpa using hprep⟩
      | ok ms =>
        obtain ⟨ms, hn, hp⟩ := ms
        obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₅
        refine ⟨fun ms' he => ?_, fun ⟨e, he⟩ => (by cases he), by simpa using hprep⟩
        cases he
        obtain ⟨g1, g2⟩ := i1 ⟨ms, hn, hp⟩ rfl
        refine ⟨fun m hm => ?_, by simpa using (clean_one (by rintro ⟨y, hy⟩; cases hy)).append g2⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [Regula.Load.LoadedModule.ofPlace]
        · simp [g1 m hm]

theorem factsOf_spec {env : Environment} {root : Root L} {toolchainDir rootDir : FilePath} {t : List (Event L E)}
    {b : Except String Regula.Load.Facts}
    (h : Runs (factsOf env root.leanPath toolchainDir rootDir : Attempt L E _).run t b) :
    (∀ f, b = .ok f → f.env = env ∧ f.toolchainDir = toolchainDir ∧ f.rootDir = rootDir ∧
      (∀ m ∈ f.modules, (⟨.findOLean root.leanPath m.name, .ok m.olean⟩ : Event L E) ∈ t) ∧ Clean t) ∧
      ((∃ e, b = .error e) → ∃ m ∈ env.header.moduleNames, ∃ e, (⟨.findOLean root.leanPath m, .error e⟩ : Event L E) ∈ t) ∧
      InputPreparation root t := by
  rw [factsOf] at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h
  obtain ⟨m1, m2, m3⟩ := readModules_spec _ h₁
  cases r with
  | error why =>
    obtain ⟨rfl, rfl⟩ := h₂
    obtain ⟨m, hm, e', he'⟩ := m2 ⟨why, rfl⟩
    exact ⟨fun _ he => (by cases he), fun _ => ⟨m, Array.mem_toList_iff.mp hm, e', by simpa using he'⟩, by simpa using m3⟩
  | ok ms =>
    obtain ⟨ms, hn, hp⟩ := ms
    obtain ⟨rfl, rfl⟩ := runs_attempt_pure_iff.mp h₂
    refine ⟨fun f he => ?_, fun ⟨e, he⟩ => (by cases he), by simpa using m3⟩
    cases he
    obtain ⟨g1, g2⟩ := m1 ⟨ms, hn, hp⟩ rfl
    exact ⟨rfl, rfl, rfl, fun m hm => by simpa using g1 m (by simpa using hm), by simpa using g2⟩

theorem replayed_spec {f : Regula.Load.Facts} {p : Regula.Closed.Prepared} {t : List (Event L E)}
    {b : Except String Regula.Closed.Prepared}
    (h : Runs (replayed f p : Attempt L E Regula.Closed.Prepared).run t b) :
    ∃ r, t = [⟨.kernelReplay (f.replayConstants p.input), r⟩] ∧
      ((r = .ok () ∧ b = .ok p) ∨ ((∃ e, r = .error e) ∧ ∃ message, b = .error message)) := by
  rw [replayed] at h
  obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  cases r with
  | ok u =>
    obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
    exact ⟨.ok u, rfl, .inl ⟨rfl, rfl⟩⟩
  | error e =>
    obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
    exact ⟨.error e, rfl, .inr ⟨⟨e, rfl⟩, _, rfl⟩⟩

theorem readAllowlist_spec {T t : List (Event L E)} {projectDir : FilePath}
    {b : Except String (List Regula.Closed.AllowEntry)} (hT : t.Sublist T)
    (h : Runs (readAllowlist projectDir : Attempt L E (List Regula.Closed.AllowEntry)).run t b) :
    (∀ allow, b = .ok allow → AllowlistRead T projectDir allow ∧ Clean t) ∧
      ((∃ why, b = .error why) → AllowlistFailed T projectDir) ∧ Quiet t := by
  unfold readAllowlist at h
  rw [Allowlist.allowlistFileName_eq] at h
  obtain ⟨t₁, t₂, rmeta, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
  obtain rfl := runs_call_iff.mp h₁
  cases rmeta with
  | error e =>
    cases e with
    | noFileOrDirectory name code details =>
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      refine ⟨fun allow he => ?_, fun ⟨_, he⟩ => (by cases he), by simpa using quiet_one (o := .symlinkMetadata _) trivial⟩
      cases he
      exact ⟨.inl ⟨name, code, details, hT.subset (by simp), rfl⟩,
        by simpa using clean_one (by rintro ⟨e', he', hn⟩; cases he'; exact hn name code details rfl)⟩
    | _ =>
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      exact ⟨fun _ he => (by cases he),
        fun _ => .inl ⟨_, hT.subset (List.mem_append_left _ (List.mem_singleton.mpr rfl)),
          by intro _ _ _ he; cases he⟩,
        by simpa using quiet_one (o := .symlinkMetadata _) trivial⟩
  | ok meta_ =>
    dsimp only at h₂
    cases hft : meta_.type with
    | file =>
      simp only [hft] at h₂
      obtain ⟨t₃, t₄, rread, rfl, h₃, h₄⟩ := runs_bind_iff.mp h₂
      obtain rfl := runs_call_iff.mp h₃
      cases rread with
      | error e =>
        obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
        exact ⟨fun _ he => (by cases he),
          fun _ => .inr (.inr (.inl ⟨meta_, e, hT.subset (by simp), hft, hT.subset (by simp)⟩)),
          by simpa using (quiet_one (o := .symlinkMetadata _) trivial).append (quiet_one (o := .readFile _) trivial)⟩
      | ok text =>
        cases hp : Regula.Closed.parseAllowlist text with
        | ok entries =>
          simp only [hp] at h₄
          obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
          refine ⟨fun allow he => ?_, fun ⟨_, he⟩ => (by cases he),
            by simpa using (quiet_one (o := .symlinkMetadata _) trivial).append (quiet_one (o := .readFile _) trivial)⟩
          cases he
          obtain ⟨j, hj, hv⟩ := (Allowlist.parseAllowlist_ok_iff text entries).mp hp
          exact ⟨.inr ⟨meta_, text, j, hT.subset (by simp), hft, hT.subset (by simp), hj, hv⟩,
            by simpa using (clean_one (by rintro ⟨e', he', -⟩; cases he')).append (clean_one (by rintro ⟨e', he'⟩; cases he'))⟩
        | error why =>
          simp only [hp] at h₄
          obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₄
          exact ⟨fun _ he => (by cases he),
            fun _ => .inr (.inr (.inr ⟨meta_, text, hT.subset (by simp), hft, hT.subset (by simp),
              fun j allow hj hv => by
                have hok := (Allowlist.parseAllowlist_ok_iff text allow).mpr ⟨j, hj, hv⟩
                rw [hp] at hok
                cases hok⟩)),
            by simpa using (quiet_one (o := .symlinkMetadata _) trivial).append (quiet_one (o := .readFile _) trivial)⟩
    | dir | symlink | other =>
      simp only [hft] at h₂
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      exact ⟨fun _ he => (by cases he),
        fun _ => .inr (.inl ⟨meta_, hT.subset (by simp), by rw [hft]; intro h; cases h⟩),
        by simpa using quiet_one (o := .symlinkMetadata _) trivial⟩

theorem inputOf_spec {T t : List (Event L E)} {root : Root L} {projectDir : FilePath} {p : Regula.Closed.Profile}
    {b : Except String Regula.Closed.Prepared}
    (hT : t.Sublist T) (h : Runs (inputOf root projectDir p : Attempt L E Regula.Closed.Prepared).run t b) :
    ((∃ f roots allow, BuildRead T root projectDir f roots allow ∧ Replayed T f (f.input roots p allow) (b.map (·.input)) ∧
        ∀ prep, b = .ok prep → Clean t) ∨
      (BuildFailed T root projectDir ∧ ∃ why, b = .error why)) ∧
      (∀ prep, b = .ok prep → prep.tables = prep.input.tables) ∧ InputPreparation root t := by
  rw [inputOf] at h
  obtain ⟨t₀, t₁', r₀, rfl, h₀, h₁'⟩ := runs_attempt_bind_iff.mp h
  have hT₀ : t₀.Sublist T := (List.sublist_append_left _ _).trans hT
  have hT₁' : t₁'.Sublist T := (List.sublist_append_right _ _).trans hT
  obtain ⟨a1, a2, a3⟩ := readAllowlist_spec hT₀ h₀
  cases r₀ with
  | error why =>
    obtain ⟨rfl, rfl⟩ := h₁'
    exact ⟨.inr ⟨.allowlist (a2 ⟨why, rfl⟩), why, rfl⟩, (fun _ he => by cases he),
      by simpa using InputPreparation.prepend (t := []) a3 (fun e he => by cases he)⟩
  | ok allow =>
    obtain ⟨hallow, hcl₀⟩ := a1 allow rfl
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h₁'
    have hT₁ : t₁.Sublist T := (List.sublist_append_left _ _).trans hT₁'
    have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT₁'
    obtain ⟨m1, m2, m3⟩ := defaultModules_spec (T := T) root root.defaultTargets hT₁.subset h₁
    cases r with
    | error why =>
      obtain ⟨rfl, rfl⟩ := h₂
      obtain ⟨tg, lib, x, hg, hl, hx⟩ := m2 ⟨why, rfl⟩
      exact ⟨.inr ⟨.library hg hl (hT₁.subset hx), why, rfl⟩, (fun _ he => by cases he),
        by simpa using InputPreparation.prepend a3 (InputPreparation.prepend (t := []) m3 (fun e he => by cases he))⟩
    | ok modules =>
      obtain ⟨hmods, hcl⟩ := m1 modules rfl
      dsimp only at h₂
      obtain ⟨t₅, t₆, r₅, rfl, h₆, h₇⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨r₆, h₈, rfl⟩ := runs_attempt_iff.mp h₆
      obtain rfl := runs_call_iff.mp h₈
      have himport {r} : InputPreparation root ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, r⟩] : List (Event L E)) := by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact .inr rfl
      cases r₆ with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₇
        exact ⟨.inr ⟨.import hmods (hT₂.subset (by simp) :
          (⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .error e⟩ : Event L E) ∈ T), _, rfl⟩,
          (fun _ he => by cases he),
          by simpa using InputPreparation.prepend a3 (InputPreparation.prepend m3 himport)⟩
      | ok env =>
        obtain ⟨t₇, t₈, r₇, rfl, h₉, h₁₀⟩ := runs_attempt_bind_iff.mp h₇
        obtain ⟨f1, f2, f3⟩ := factsOf_spec h₉
        have hprep : InputPreparation root (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++ t₇))) := by
          refine InputPreparation.prepend a3 (InputPreparation.prepend m3 fun x hx => ?_)
          rcases List.mem_append.mp hx with hx | hx
          · exact himport x hx
          · exact f3 x hx
        cases r₇ with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₁₀
          obtain ⟨m, hm, e', he'⟩ := f2 ⟨why, rfl⟩
          have hf : (⟨.findOLean root.leanPath m, .error e'⟩ : Event L E) ∈ T := hT₂.subset (by simp [he'])
          exact ⟨.inr ⟨.search hmods (hT₂.subset (by simp) :
            (⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩ : Event L E) ∈ T) hm hf, why, rfl⟩,
            (fun _ he => by cases he),
            by simpa using hprep⟩
        | ok f =>
          obtain ⟨t₉, t₁₀, r₉, rfl, h₁₁, h₁₂⟩ := runs_attempt_bind_iff.mp h₁₀
          obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₁₁
          obtain ⟨he, ht, hr, hm, hcl₇⟩ := f1 f rfl
          have hcl₆ : Clean ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] : List (Event L E)) :=
            clean_one (by rintro ⟨y, hy⟩; cases hy)
          have hread : BuildRead T root projectDir f (modules.map (·.1)) allow := by
            refine ⟨hallow, modules, hmods, rfl, ?_, ht, hr, fun m hm' => ?_⟩
            · rw [he]
              exact hT₂.subset (by simp)
            · refine hT₂.subset ?_
              simp [hm m hm']
          have hcl₈ : Clean (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++ t₇))) :=
            by simpa [List.append_assoc] using hcl₀.append (hcl.append (hcl₆.append hcl₇))
          cases hin : f.prepare (modules.map (·.1)) p allow with
          | error why =>
            rw [hin] at h₁₂
            obtain ⟨rfl, rfl⟩ := h₁₂
            have hinp : f.input (modules.map (·.1)) p allow = .error why := by
              rw [Regula.Load.Facts.input_eq_prepare_map f (modules.map (·.1)) p allow, hin]; rfl
            exact ⟨.inl ⟨f, modules.map (·.1), allow, hread, by rw [hinp]; simp [Replayed, Except.map], fun _ he' => (by cases he')⟩,
              (fun _ he' => by cases he'), by simpa using hprep⟩
          | ok prep =>
            rw [hin] at h₁₂
            have htables : prep.tables = prep.input.tables := f.prepare_tables _ _ _ hin
            obtain ⟨r, rfl, hr'⟩ := replayed_spec h₁₂
            have hmemR : (⟨.kernelReplay (f.replayConstants prep.input), r⟩ : Event L E) ∈ T := hT₂.subset (by simp)
            have hprepR : InputPreparation root (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++
                (t₇ ++ ([] ++ [⟨.kernelReplay (f.replayConstants prep.input), r⟩]))))) := by
              refine InputPreparation.prepend a3 (InputPreparation.prepend m3 fun x hx => ?_)
              simp only [List.nil_append, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | hx | rfl
              · exact himport x (List.mem_singleton.mpr hx)
              · exact f3 x hx
              · exact .inl trivial
            have hinp : f.input (modules.map (·.1)) p allow = .ok prep.input := by
              rw [Regula.Load.Facts.input_eq_prepare_map f (modules.map (·.1)) p allow, hin]; rfl
            refine ⟨.inl ⟨f, modules.map (·.1), allow, hread, ?_, fun j hj => ?_⟩, fun j hj => ?_,
              by simpa [List.append_assoc] using hprepR⟩
            · rw [hinp]
              simp only [Replayed]
              refine ⟨r, hmemR, ?_⟩
              rcases hr' with ⟨rfl, rfl⟩ | ⟨he', msg, rfl⟩
              · exact .inl ⟨rfl, rfl⟩
              · exact .inr ⟨he', msg, rfl⟩
            · rcases hr' with ⟨rfl, -⟩ | ⟨-, message, hm'⟩
              · have hcl₉ : Clean ([⟨.kernelReplay (f.replayConstants prep.input), .ok ()⟩] : List (Event L E)) :=
                  clean_one (by rintro ⟨y, hy⟩; cases hy)
                simpa [List.append_assoc] using hcl₈.append hcl₉
              · rw [hm'] at hj
                cases hj
            · rcases hr' with ⟨-, rfl⟩ | ⟨-, message, rfl⟩
              · cases hj
                exact htables
              · cases hj

theorem replayedShard_spec {f : Regula.Load.Facts} {p : Regula.Closed.Prepared}
    {shard : Regula.ShardReceipt.ShardSpec} {t : List (Event L E)}
    {b : Except String (Regula.Closed.Prepared × Std.HashMap Name Lean.ConstantInfo × Regula.ReplayPartition.ReplayPlan)}
    (h : Runs (replayedShard f p shard : Attempt L E _).run t b) :
    match Regula.ReplayPartition.buildPlan (f.replayConstants p.input) with
    | .error _ => t = [] ∧ ∃ message, b = .error message
    | .ok plan =>
      ∃ r, t = [⟨.kernelReplayShard plan shard, r⟩] ∧
        ((r = .ok () ∧ b = .ok (p, f.replayConstants p.input, plan)) ∨ ((∃ e, r = .error e) ∧ ∃ message, b = .error message)) := by
  rw [replayedShard] at h
  dsimp only at h
  cases hplan : Regula.ReplayPartition.buildPlan (f.replayConstants p.input) with
  | error why =>
    rw [hplan] at h
    obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h
    exact ⟨rfl, _, rfl⟩
  | ok plan =>
    rw [hplan] at h
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_bind_iff.mp h
    obtain rfl := runs_call_iff.mp h₁
    cases r with
    | ok u =>
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      exact ⟨.ok u, rfl, .inl ⟨rfl, rfl⟩⟩
    | error e =>
      obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₂
      exact ⟨.error e, rfl, .inr ⟨⟨e, rfl⟩, _, rfl⟩⟩

theorem inputOfShard_spec {T t : List (Event L E)} {root : Root L} {projectDir : FilePath} {p : Regula.Closed.Profile}
    {shard : Regula.ShardReceipt.ShardSpec}
    {b : Except String (Regula.Closed.Prepared × Std.HashMap Name Lean.ConstantInfo × Regula.ReplayPartition.ReplayPlan)}
    (hT : t.Sublist T) (h : Runs (inputOfShard root projectDir p shard : Attempt L E _).run t b) :
    ((∃ f roots allow, BuildRead T root projectDir f roots allow ∧ ReplayedShard T f shard (f.input roots p allow) (b.map (·.1.input)) ∧
        ∀ prep rc plan, b = .ok (prep, rc, plan) →
          rc = f.replayConstants prep.input ∧ f.input roots p allow = .ok prep.input ∧
          Regula.ReplayPartition.buildPlan (f.replayConstants prep.input) = .ok plan ∧
          (⟨.kernelReplayShard plan shard, .ok ()⟩ : Event L E) ∈ T ∧ Clean t) ∨
      (BuildFailed T root projectDir ∧ ∃ why, b = .error why)) ∧
      (∀ prep rc plan, b = .ok (prep, rc, plan) → prep.tables = prep.input.tables) ∧
      InputPreparation root t := by
  rw [inputOfShard] at h
  obtain ⟨t₀, t₁', r₀, rfl, h₀, h₁'⟩ := runs_attempt_bind_iff.mp h
  have hT₀ : t₀.Sublist T := (List.sublist_append_left _ _).trans hT
  have hT₁' : t₁'.Sublist T := (List.sublist_append_right _ _).trans hT
  obtain ⟨a1, a2, a3⟩ := readAllowlist_spec hT₀ h₀
  cases r₀ with
  | error why =>
    obtain ⟨rfl, rfl⟩ := h₁'
    exact ⟨.inr ⟨.allowlist (a2 ⟨why, rfl⟩), why, rfl⟩, (fun _ _ _ he => by cases he),
      by simpa using InputPreparation.prepend (t := []) a3 (fun e he => by cases he)⟩
  | ok allow =>
    obtain ⟨hallow, hcl₀⟩ := a1 allow rfl
    obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := runs_attempt_bind_iff.mp h₁'
    have hT₁ : t₁.Sublist T := (List.sublist_append_left _ _).trans hT₁'
    have hT₂ : t₂.Sublist T := (List.sublist_append_right _ _).trans hT₁'
    obtain ⟨m1, m2, m3⟩ := defaultModules_spec (T := T) root root.defaultTargets hT₁.subset h₁
    cases r with
    | error why =>
      obtain ⟨rfl, rfl⟩ := h₂
      obtain ⟨tg, lib, x, hg, hl, hx⟩ := m2 ⟨why, rfl⟩
      exact ⟨.inr ⟨.library hg hl (hT₁.subset hx), why, rfl⟩, (fun _ _ _ he => by cases he),
        by simpa using InputPreparation.prepend a3 (InputPreparation.prepend (t := []) m3 (fun e he => by cases he))⟩
    | ok modules =>
      obtain ⟨hmods, hcl⟩ := m1 modules rfl
      dsimp only at h₂
      obtain ⟨t₅, t₆, r₅, rfl, h₆, h₇⟩ := runs_attempt_bind_iff.mp h₂
      obtain ⟨r₆, h₈, rfl⟩ := runs_attempt_iff.mp h₆
      obtain rfl := runs_call_iff.mp h₈
      have himport {r} : InputPreparation root ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, r⟩] : List (Event L E)) := by
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact .inr rfl
      cases r₆ with
      | error e =>
        obtain ⟨rfl, rfl⟩ := h₇
        exact ⟨.inr ⟨.import hmods (hT₂.subset (by simp) :
          (⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .error e⟩ : Event L E) ∈ T), _, rfl⟩,
          (fun _ _ _ he => by cases he),
          by simpa using InputPreparation.prepend a3 (InputPreparation.prepend m3 himport)⟩
      | ok env =>
        obtain ⟨t₇, t₈, r₇, rfl, h₉, h₁₀⟩ := runs_attempt_bind_iff.mp h₇
        obtain ⟨f1, f2, f3⟩ := factsOf_spec h₉
        have hprep : InputPreparation root (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++ t₇))) := by
          refine InputPreparation.prepend a3 (InputPreparation.prepend m3 fun x hx => ?_)
          rcases List.mem_append.mp hx with hx | hx
          · exact himport x hx
          · exact f3 x hx
        cases r₇ with
        | error why =>
          obtain ⟨rfl, rfl⟩ := h₁₀
          obtain ⟨m, hm, e', he'⟩ := f2 ⟨why, rfl⟩
          have hf : (⟨.findOLean root.leanPath m, .error e'⟩ : Event L E) ∈ T := hT₂.subset (by simp [he'])
          exact ⟨.inr ⟨.search hmods (hT₂.subset (by simp) :
            (⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩ : Event L E) ∈ T) hm hf, why, rfl⟩,
            (fun _ _ _ he => by cases he),
            by simpa using hprep⟩
        | ok f =>
          obtain ⟨t₉, t₁₀, r₉, rfl, h₁₁, h₁₂⟩ := runs_attempt_bind_iff.mp h₁₀
          obtain ⟨rfl, rfl⟩ := runs_done_iff.mp h₁₁
          obtain ⟨he, ht, hr, hm, hcl₇⟩ := f1 f rfl
          have hcl₆ : Clean ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] : List (Event L E)) :=
            clean_one (by rintro ⟨y, hy⟩; cases hy)
          have hread : BuildRead T root projectDir f (modules.map (·.1)) allow := by
            refine ⟨hallow, modules, hmods, rfl, ?_, ht, hr, fun m hm' => ?_⟩
            · rw [he]
              exact hT₂.subset (by simp)
            · refine hT₂.subset ?_
              simp [hm m hm']
          have hcl₈ : Clean (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++ t₇))) :=
            by simpa [List.append_assoc] using hcl₀.append (hcl.append (hcl₆.append hcl₇))
          cases hin : f.prepare (modules.map (·.1)) p allow with
          | error why =>
            rw [hin] at h₁₂
            obtain ⟨rfl, rfl⟩ := h₁₂
            have hinp : f.input (modules.map (·.1)) p allow = .error why := by
              rw [Regula.Load.Facts.input_eq_prepare_map f (modules.map (·.1)) p allow, hin]; rfl
            exact ⟨.inl ⟨f, modules.map (·.1), allow, hread, by rw [hinp]; simp [ReplayedShard, Except.map], fun _ _ _ he' => by cases he'⟩,
              (fun _ _ _ he' => by cases he'), by simpa using hprep⟩
          | ok prep =>
            rw [hin] at h₁₂
            have htables : prep.tables = prep.input.tables := f.prepare_tables _ _ _ hin
            have hrep := replayedShard_spec h₁₂
            have hinp : f.input (modules.map (·.1)) p allow = .ok prep.input := by
              rw [Regula.Load.Facts.input_eq_prepare_map f (modules.map (·.1)) p allow, hin]; rfl
            cases hplan : Regula.ReplayPartition.buildPlan (f.replayConstants prep.input) with
            | error why =>
              rw [hplan] at hrep
              obtain ⟨rfl, msg, rfl⟩ := hrep
              refine ⟨.inl ⟨f, modules.map (·.1), allow, hread, ?_, fun _ _ _ hj => by cases hj⟩,
                (fun _ _ _ hj => by cases hj), by simpa using hprep⟩
              rw [hinp]
              simp only [ReplayedShard, hplan, Except.map]
              exact ⟨msg, rfl⟩
            | ok plan =>
              rw [hplan] at hrep
              obtain ⟨r, rfl, hr'⟩ := hrep
              have hmemR : (⟨.kernelReplayShard plan shard, r⟩ : Event L E) ∈ T := hT₂.subset (by simp)
              have hprepR : InputPreparation root (t₀ ++ (t₁ ++ ([⟨.importForRules root.leanPath (modules.map (·.1)).toArray, .ok env⟩] ++
                  (t₇ ++ ([] ++ [⟨.kernelReplayShard plan shard, r⟩]))))) := by
                refine InputPreparation.prepend a3 (InputPreparation.prepend m3 fun x hx => ?_)
                simp only [List.nil_append, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | hx | rfl
                · exact himport x (List.mem_singleton.mpr hx)
                · exact f3 x hx
                · exact .inl trivial
              refine ⟨.inl ⟨f, modules.map (·.1), allow, hread, ?_, fun j f' pl hj => ?_⟩, fun j f' pl hj => ?_,
                by simpa [List.append_assoc] using hprepR⟩
              · rw [hinp]
                simp only [ReplayedShard, hplan]
                refine ⟨r, hmemR, ?_⟩
                rcases hr' with ⟨rfl, rfl⟩ | ⟨he', msg, rfl⟩
                · exact .inl ⟨rfl, rfl⟩
                · exact .inr ⟨he', msg, rfl⟩
              · rcases hr' with ⟨rfl, hok⟩ | ⟨-, message, hm'⟩
                · rw [hok] at hj
                  cases hj
                  have hcl₉ : Clean ([⟨.kernelReplayShard plan shard, .ok ()⟩] : List (Event L E)) :=
                    clean_one (by rintro ⟨y, hy⟩; cases hy)
                  exact ⟨rfl, hinp, hplan, hmemR, by simpa [List.append_assoc] using hcl₈.append hcl₉⟩
                · rw [hm'] at hj
                  cases hj
              · rcases hr' with ⟨-, rfl⟩ | ⟨-, message, rfl⟩
                · cases hj
                  exact htables
                · cases hj

end RegulaSpecification.Effects
