module

public import Lean.Elab.Import
public import Lean.ExtraModUses
public import Regula.DiagnosticsGate
public import Regula.Shell
import all Init.Meta.Defs
import all Init.System.FilePath
import all Init.System.IO
import all Init.System.ST
import all Regula.DiagnosticsGate

@[expose] public section

namespace RegulaSpecification.GateProgram

open Regula.DiagnosticsGate

theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {w w₁ : ST.Internal.Void IO.RealWorld} {a : α}
    (h : x w = .ok a w₁) : (x >>= f) w = f a w₁ := by
  show EST.bind x f w = _
  simp [EST.bind, h]

theorem io_bind_error {α β : Type} {x : IO α} {f : α → IO β} {w w₁ : ST.Internal.Void IO.RealWorld} {e : IO.Error}
    (h : x w = .error e w₁) : (x >>= f) w = .error e w₁ := by
  show EST.bind x f w = _
  simp [EST.bind, h]

theorem io_tryCatch_ok {α : Type} {x : IO α} {h : IO.Error → IO α} {w w₁ : ST.Internal.Void IO.RealWorld} {a : α}
    (hx : x w = .ok a w₁) : (tryCatch x h) w = .ok a w₁ := by
  show EST.tryCatch x h w = _
  simp [EST.tryCatch, hx]

theorem io_tryCatch_error {α : Type} {x : IO α} {h : IO.Error → IO α} {w w₁ : ST.Internal.Void IO.RealWorld} {e : IO.Error}
    (hx : x w = .error e w₁) : (tryCatch x h) w = h e w₁ := by
  show EST.tryCatch x h w = _
  simp [EST.tryCatch, hx]

theorem io_bind_assoc {α β γ : Type} (x : IO α) (f : α → IO β) (g : β → IO γ)
    (w : ST.Internal.Void IO.RealWorld) :
    ((x >>= f) >>= g) w = (x >>= fun a => f a >>= g) w := by
  show EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
  cases hx : x w <;> simp [EST.bind, hx]

theorem io_bind_tryCatch_error {α β : Type} {x : IO α} {h : IO.Error → IO α} {f : α → IO β}
    {w w₁ : ST.Internal.Void IO.RealWorld} {e : IO.Error} (hx : x w = .error e w₁) :
    ((tryCatch x h) >>= f) w = ((h e) >>= f) w₁ := by
  show EST.bind (EST.tryCatch x h) f w = EST.bind (h e) f w₁
  simp [EST.bind, EST.tryCatch, hx]

theorem io_bind_throw {α β : Type} (e : IO.Error) (f : α → IO β) (w : ST.Internal.Void IO.RealWorld) :
    ((throw e : IO α) >>= f) w = .error e w := by
  rfl

theorem io_ofExcept_ok {α ε : Type} [ToString ε] {x : Except ε α} {w w' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (IO.ofExcept x : IO α) w = .ok a w') : x = .ok a ∧ w = w' := by
  cases x with
  | error e => cases h
  | ok b =>
    obtain ⟨hab, hw⟩ := EST.Out.ok.inj h
    subst hab; subst hw
    exact ⟨rfl, rfl⟩

theorem io_return_one_ne_zero {α : Type} {x : IO α} {w w' : ST.Internal.Void IO.RealWorld}
    (h : (x >>= fun _ => (pure (1 : UInt32) : IO UInt32)) w = .ok 0 w') : False := by
  cases hx : x w with
  | error _ _ => rw [io_bind_error hx] at h; cases h
  | ok _ _ =>
    rw [io_bind_ok hx] at h
    exact absurd (EST.Out.ok.inj h).1 (by decide)

theorem io_bind_ne_zero {α : Type} {x : IO α} {f : α → IO UInt32} {w w' : ST.Internal.Void IO.RealWorld}
    (hf : ∀ a w₁, f a w₁ ≠ .ok 0 w') (h : (x >>= f) w = .ok 0 w') : False := by
  cases hx : x w with
  | error _ _ => rw [io_bind_error hx] at h; cases h
  | ok a w₁ => rw [io_bind_ok hx] at h; exact hf a w₁ h

inductive FinallyOutcome {α β : Type} (x : IO α) (f : IO β) (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld α → Prop where
  | okOk (a : α) (b : β) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      x w = .ok a w₁ → f w₁ = .ok b w₂ → FinallyOutcome x f w (.ok a w₂)
  | okError (a : α) (e' : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      x w = .ok a w₁ → f w₁ = .error e' w₂ → FinallyOutcome x f w (.error e' w₂)
  | errorOk (e : IO.Error) (b : β) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      x w = .error e w₁ → f w₁ = .ok b w₂ → FinallyOutcome x f w (.error e w₂)
  | errorError (e e' : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      x w = .error e w₁ → f w₁ = .error e' w₂ → FinallyOutcome x f w (.error e' w₂)

theorem finally_spec {α β : Type} (x : IO α) (f : IO β) (w : ST.Internal.Void IO.RealWorld) :
    FinallyOutcome x f w ((tryFinally x f) w) := by
  have hu : (tryFinally' x (fun _ => f) : IO (α × β)) w =
      (MonadFinally.tryFinally' (m := EST IO.Error IO.RealWorld) x (fun _ => f)) w := rfl
  have ht : (tryFinally x f) w =
      ((tryFinally' x (fun _ => f) : IO (α × β)) >>= fun p => pure p.1) w := rfl
  rw [ht]
  cases hx : x w with
  | error e w₁ =>
    cases hf : f w₁ with
    | error e' w₂ =>
      have hk : (tryFinally' x (fun _ => f) : IO (α × β)) w = .error e' w₂ := by
        rw [hu]; unfold MonadFinally.tryFinally'; simp only [instMonadFinallyEST]; simp [hx, hf]
      rw [io_bind_error hk]
      exact .errorError e e' w₁ w₂ hx hf
    | ok b w₂ =>
      have hk : (tryFinally' x (fun _ => f) : IO (α × β)) w = .error e w₂ := by
        rw [hu]; unfold MonadFinally.tryFinally'; simp only [instMonadFinallyEST]; simp [hx, hf]
      rw [io_bind_error hk]
      exact .errorOk e b w₁ w₂ hx hf
  | ok a₀ w₁ =>
    cases hf : f w₁ with
    | error e' w₂ =>
      have hk : (tryFinally' x (fun _ => f) : IO (α × β)) w = .error e' w₂ := by
        rw [hu]; unfold MonadFinally.tryFinally'; simp only [instMonadFinallyEST]; simp [hx, hf]
      rw [io_bind_error hk]
      exact .okError a₀ e' w₁ w₂ hx hf
    | ok b w₂ =>
      have hk : (tryFinally' x (fun _ => f) : IO (α × β)) w = .ok (a₀, b) w₂ := by
        rw [hu]; unfold MonadFinally.tryFinally'; simp only [instMonadFinallyEST]; simp [hx, hf]
      rw [io_bind_ok hk]
      exact .okOk a₀ b w₁ w₂ hx hf

theorem finally_ok {α β : Type} {x : IO α} {f : IO β} {w w' : ST.Internal.Void IO.RealWorld} {a : α}
    (h : (tryFinally x f) w = .ok a w') : ∃ w₁, x w = .ok a w₁ ∧ ∃ b, f w₁ = .ok b w' := by
  have hs := finally_spec x f w
  rw [h] at hs
  cases hs with
  | okOk a₀ b w₁ w₂ hx hf => exact ⟨w₁, hx, b, hf⟩

def stepRequest (step : Step) : IO.Process.SpawnArgs where
  cmd := "lake"
  args := step.arguments.toArray
  cwd := some (System.FilePath.mk step.dir)
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", step.full), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", none)]

def StepRan (step : Step) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ w₁ w₂, ∃ child : IO.Process.Child (stepRequest step).toStdioConfig,
    announce step w = .ok () w₁ ∧ IO.Process.spawn (stepRequest step) w₁ = .ok child w₂ ∧ child.wait w₂ = .ok code w'

theorem runStep_ran (step : Step) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) (h : runStep step w = .ok code w') :
    StepRan step code w w' := by
  unfold runStep at h
  cases ha : announce step w with
  | error e w₁ =>
    rw [io_bind_error ha] at h
    cases h
  | ok u w₁ =>
    cases u
    rw [io_bind_ok ha] at h
    change ((IO.Process.spawn (stepRequest step)) >>= IO.Process.Child.wait) w₁ = .ok code w' at h
    cases hs : IO.Process.spawn (stepRequest step) w₁ with
    | error e w₂ =>
      rw [io_bind_error hs] at h
      cases h
    | ok child w₂ =>
      rw [io_bind_ok hs] at h
      exact ⟨w₁, w₂, child, ha, hs, h⟩

inductive StepsAllZero : List Step → ST.Internal.Void IO.RealWorld → ST.Internal.Void IO.RealWorld → Prop where
  | nil (w : ST.Internal.Void IO.RealWorld) : StepsAllZero [] w w
  | cons {step : Step} {rest : List Step} {w w₁ w₂ : ST.Internal.Void IO.RealWorld} :
      StepRan step 0 w w₁ → StepsAllZero rest w₁ w₂ → StepsAllZero (step :: rest) w w₂

theorem StepsAllZero.mem {steps : List Step} {w w' : ST.Internal.Void IO.RealWorld}
    (h : StepsAllZero steps w w') : ∀ s ∈ steps, ∃ w₁ w₂, StepRan s 0 w₁ w₂ := by
  induction h with
  | nil _ => simp
  | cons hstep _ ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, _, hstep⟩
    · exact ih s hs

inductive StepsOutcome (steps : List Step) (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld (Option (Step × UInt32)) → Prop where
  | allZero (w' : ST.Internal.Void IO.RealWorld) :
      StepsAllZero steps w w' →
      StepsOutcome steps w (.ok none w')
  | failed (pre post : List Step) (step : Step) (code : UInt32) (w₁ w' : ST.Internal.Void IO.RealWorld) :
      steps = pre ++ step :: post →
      StepsAllZero pre w w₁ →
      StepRan step code w₁ w' →
      code ≠ 0 →
      StepsOutcome steps w (.ok (some (step, code)) w')
  | errored (pre post : List Step) (step : Step) (e : IO.Error) (w₁ w' : ST.Internal.Void IO.RealWorld) :
      steps = pre ++ step :: post →
      StepsAllZero pre w w₁ →
      runStep step w₁ = .error e w' →
      StepsOutcome steps w (.error e w')

theorem runSteps_outcome (steps : List Step) (w : ST.Internal.Void IO.RealWorld) :
    StepsOutcome steps w (runSteps runStep steps w) := by
  induction steps generalizing w with
  | nil =>
    rw [runSteps.eq_def]
    exact .allZero w (.nil w)
  | cons step rest ih =>
    rw [runSteps.eq_def]
    dsimp only
    cases hrun : runStep step w with
    | error e w₁ =>
      rw [io_bind_error hrun]
      exact .errored [] rest step e w w₁ rfl (.nil w) hrun
    | ok code w₁ =>
      rw [io_bind_ok hrun]
      have hran := runStep_ran step code w w₁ hrun
      by_cases hzero : code = 0
      · subst hzero
        have hbeq : ((0 : UInt32) == 0) = true := rfl
        simp only [hbeq, ↓reduceIte]
        have hih := ih w₁
        generalize hrestEq : runSteps runStep rest w₁ = restRes at hih ⊢
        cases hih with
        | allZero w' hrest =>
          exact .allZero w' (.cons hran hrest)
        | failed pre post s c w₂ w' heq hpre hs hc =>
          exact .failed (step :: pre) post s c w₂ w' (by simp [heq]) (.cons hran hpre) hs hc
        | errored pre post s e w₂ w' heq hpre hs =>
          exact .errored (step :: pre) post s e w₂ w' (by simp [heq]) (.cons hran hpre) hs
      · have hbeq : (code == 0) = false := by simp [hzero]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact .failed [] rest step code w w₁ rfl (.nil w) hran hzero

theorem runSteps_allZero (steps : List Step) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runSteps runStep steps w = .ok none w') : StepsAllZero steps w w' := by
  have ho := runSteps_outcome steps w
  rw [h] at ho
  cases ho with
  | allZero _ hall => exact hall

theorem runSteps_io (run : Step → IO UInt32) (steps : List Step) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runSteps run steps w = .ok none w') :
    ∀ s ∈ steps, ∃ w₁ w₂, run s w₁ = .ok 0 w₂ := by
  induction steps generalizing w with
  | nil => simp
  | cons step rest ih =>
    intro s hs
    rw [runSteps] at h
    cases hrun : run step w with
    | error e w₁ =>
      rw [io_bind_error hrun] at h
      cases h
    | ok code w₁ =>
      rw [io_bind_ok hrun] at h
      split at h
      · rename_i hc
        have hzero : code = 0 := by simpa using hc
        subst hzero
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨w, w₁, hrun⟩
        · exact ih w₁ h s hs
      · cases h

def expectedSha256Spec : NoCommentsTarget → String
  | .darwinArm64 => "071190b3c7fde9653ae7013492339f6a85f694da7357b8da3dc3a7671917d63a"
  | .linuxX86_64 => "d0edc7d21059a0e9607c55cb6492825e8cb88cc0f3984f357f490369dcbb7fe9"

def noCommentsRemoteBaseRefSpec : String := "refs/remotes/origin/main"

def noCommentsLocalBaseRefSpec : String := "refs/heads/main"

def noCommentsArgsSpec (baseRef : String) : List String := ["check", "--base-ref", baseRef]

def gitShowRefRequestSpec (fullRef : String) : IO.Process.SpawnArgs where
  cmd := "git"
  args := #["show-ref", "--verify", "--quiet", fullRef]
  cwd := some (System.FilePath.mk ".")
  stdin := .null

def gitRevParseCommitRequestSpec (fullRef : String) : IO.Process.SpawnArgs where
  cmd := "git"
  args := #["rev-parse", "--verify", "--quiet", fullRef ++ "^{commit}"]
  cwd := some (System.FilePath.mk ".")
  stdin := .null

theorem noCommentsRemoteBaseRef_eq : noCommentsRemoteBaseRef = noCommentsRemoteBaseRefSpec := by rfl

theorem noCommentsLocalBaseRef_eq : noCommentsLocalBaseRef = noCommentsLocalBaseRefSpec := by rfl

theorem gitShowRefRequest_eq (fullRef : String) :
    gitShowRefRequest fullRef = gitShowRefRequestSpec fullRef := by
  rfl

theorem gitRevParseCommitRequest_eq (fullRef : String) :
    gitRevParseCommitRequest fullRef = gitRevParseCommitRequestSpec fullRef := by
  rfl

def CommitRefChecked (fullRef : String) (present : Bool) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  (∃ out : IO.Process.Output,
    (IO.Process.output (gitShowRefRequestSpec fullRef) : IO IO.Process.Output) w = .ok out w' ∧
    out.exitCode ≠ 0 ∧ present = false) ∨
  (∃ w₁, ∃ showOut revOut : IO.Process.Output,
    (IO.Process.output (gitShowRefRequestSpec fullRef) : IO IO.Process.Output) w = .ok showOut w₁ ∧
    showOut.exitCode = 0 ∧
    (IO.Process.output (gitRevParseCommitRequestSpec fullRef) : IO IO.Process.Output) w₁ = .ok revOut w' ∧
    present = (revOut.exitCode == 0))

inductive HasCommitRefOutcome (fullRef : String) (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld Bool → Prop where
  | checked (present : Bool) (w' : ST.Internal.Void IO.RealWorld) :
      CommitRefChecked fullRef present w w' →
      HasCommitRefOutcome fullRef w (.ok present w')
  | showRefError (e : IO.Error) (w' : ST.Internal.Void IO.RealWorld) :
      (IO.Process.output (gitShowRefRequestSpec fullRef) : IO IO.Process.Output) w = .error e w' →
      HasCommitRefOutcome fullRef w (.error e w')
  | revParseError (showOut : IO.Process.Output) (e : IO.Error) (w₁ w' : ST.Internal.Void IO.RealWorld) :
      (IO.Process.output (gitShowRefRequestSpec fullRef) : IO IO.Process.Output) w = .ok showOut w₁ →
      showOut.exitCode = 0 →
      (IO.Process.output (gitRevParseCommitRequestSpec fullRef) : IO IO.Process.Output) w₁ = .error e w' →
      HasCommitRefOutcome fullRef w (.error e w')

theorem hasCommitRef_outcome (fullRef : String) (w : ST.Internal.Void IO.RealWorld) :
    HasCommitRefOutcome fullRef w (hasCommitRef fullRef w) := by
  unfold hasCommitRef
  rw [gitShowRefRequest_eq, gitRevParseCommitRequest_eq]
  cases hs : (IO.Process.output (gitShowRefRequestSpec fullRef) : IO IO.Process.Output) w with
  | error e w₁ =>
    rw [io_bind_error hs]
    exact .showRefError e w₁ hs
  | ok showOut w₁ =>
    rw [io_bind_ok hs]
    by_cases hzero : showOut.exitCode = 0
    · have hne : (showOut.exitCode != 0) = false := by simp [hzero]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hr : (IO.Process.output (gitRevParseCommitRequestSpec fullRef) : IO IO.Process.Output) w₁ with
      | error e w₂ =>
        rw [io_bind_error hr]
        exact .revParseError showOut e w₁ w₂ hs hzero hr
      | ok revOut w₂ =>
        rw [io_bind_ok hr]
        exact .checked (revOut.exitCode == 0) w₂ (.inr ⟨w₁, showOut, revOut, hs, hzero, hr, rfl⟩)
    · have hne : (showOut.exitCode != 0) = true := by simp [hzero]
      simp only [hne, ↓reduceIte]
      exact .checked false w₁ (.inl ⟨showOut, hs, hzero, rfl⟩)

def NoCommentsBaseRefResolved (baseRef : String) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  (CommitRefChecked noCommentsRemoteBaseRefSpec true w w' ∧ baseRef = noCommentsRemoteBaseRefSpec) ∨
  (∃ w₁,
    CommitRefChecked noCommentsRemoteBaseRefSpec false w w₁ ∧
    CommitRefChecked noCommentsLocalBaseRefSpec true w₁ w' ∧
    baseRef = noCommentsLocalBaseRefSpec)

inductive ResolveBaseRefOutcome (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld String → Prop where
  | resolved (baseRef : String) (w' : ST.Internal.Void IO.RealWorld) :
      NoCommentsBaseRefResolved baseRef w w' →
      ResolveBaseRefOutcome w (.ok baseRef w')
  | remoteError (e : IO.Error) (w' : ST.Internal.Void IO.RealWorld) :
      HasCommitRefOutcome noCommentsRemoteBaseRefSpec w (.error e w') →
      ResolveBaseRefOutcome w (.error e w')
  | localError (e : IO.Error) (w₁ w' : ST.Internal.Void IO.RealWorld) :
      CommitRefChecked noCommentsRemoteBaseRefSpec false w w₁ →
      HasCommitRefOutcome noCommentsLocalBaseRefSpec w₁ (.error e w') →
      ResolveBaseRefOutcome w (.error e w')
  | missingBoth (e : IO.Error) (w₁ w' : ST.Internal.Void IO.RealWorld) :
      CommitRefChecked noCommentsRemoteBaseRefSpec false w w₁ →
      CommitRefChecked noCommentsLocalBaseRefSpec false w₁ w' →
      ResolveBaseRefOutcome w (.error e w')

theorem resolveNoCommentsBaseRef_outcome (w : ST.Internal.Void IO.RealWorld) :
    ResolveBaseRefOutcome w (resolveNoCommentsBaseRef w) := by
  unfold resolveNoCommentsBaseRef
  rw [noCommentsRemoteBaseRef_eq, noCommentsLocalBaseRef_eq]
  have hrem := hasCommitRef_outcome noCommentsRemoteBaseRefSpec w
  cases hr : hasCommitRef noCommentsRemoteBaseRefSpec w with
  | error e w₁ =>
    rw [io_bind_error hr]
    rw [hr] at hrem
    exact .remoteError e w₁ hrem
  | ok presentRem w₁ =>
    rw [io_bind_ok hr]
    rw [hr] at hrem
    cases hrem with
    | checked _ _ hcrem =>
      cases presentRem with
      | true =>
        simp only [↓reduceIte]
        exact .resolved noCommentsRemoteBaseRefSpec w₁ (.inl ⟨hcrem, rfl⟩)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hloc := hasCommitRef_outcome noCommentsLocalBaseRefSpec w₁
        cases hl : hasCommitRef noCommentsLocalBaseRefSpec w₁ with
        | error e w₂ =>
          rw [io_bind_error hl]
          rw [hl] at hloc
          exact .localError e w₁ w₂ hcrem hloc
        | ok presentLoc w₂ =>
          rw [io_bind_ok hl]
          rw [hl] at hloc
          cases hloc with
          | checked _ _ hcloc =>
            cases presentLoc with
            | true =>
              simp only [↓reduceIte]
              exact .resolved noCommentsLocalBaseRefSpec w₂ (.inr ⟨w₁, hcrem, hcloc, rfl⟩)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact .missingBoth _ w₁ w₂ hcrem hcloc

theorem resolveNoCommentsBaseRef_ok (baseRef : String) (w w' : ST.Internal.Void IO.RealWorld)
    (h : resolveNoCommentsBaseRef w = .ok baseRef w') :
    NoCommentsBaseRefResolved baseRef w w' := by
  have ho := resolveNoCommentsBaseRef_outcome w
  rw [h] at ho
  cases ho with
  | resolved _ _ hr => exact hr

def sha256RequestSpec : NoCommentsTarget → System.FilePath → IO.Process.SpawnArgs
  | .darwinArm64, path =>
    { cmd := "shasum", args := #["-a", "256", "--", path.toString], stdin := .null }
  | .linuxX86_64, path =>
    { cmd := "sha256sum", args := #["--", path.toString], stdin := .null }

theorem target_sha256_eq (target : NoCommentsTarget) :
    target.sha256 = expectedSha256Spec target := by
  cases target <;> rfl

theorem sha256Request_eq (target : NoCommentsTarget) (path : System.FilePath) :
    sha256Request target path = sha256RequestSpec target path := by
  cases target <;> rfl

def Sha256OutputMatches (digest stdout : String) : Prop :=
  ∃ name : String,
    name ≠ "" ∧ '\n' ∉ name.toList ∧
    (stdout = digest ++ "  " ++ name ++ "\n" ∨
     stdout = "\\" ++ digest ++ "  " ++ name ++ "\n")

theorem isSingleFileLine_iff (cs : List Char) :
    isSingleFileLine cs = true ↔
      ∃ name : String, name ≠ "" ∧ '\n' ∉ name.toList ∧ cs = name.toList ++ ['\n'] := by
  unfold isSingleFileLine
  cases hr : cs.reverse with
  | nil =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro name _ _ hcs
    have hrev := congrArg List.reverse hcs
    simp [hr] at hrev
  | cons c rname =>
    by_cases hc : c = '\n'
    · subst hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
      constructor
      · rintro ⟨hne, hmem⟩
        have hnotmem : '\n' ∉ rname := by
          intro hm
          have ht : rname.contains '\n' = true := List.contains_iff_mem.mpr hm
          rw [ht] at hmem
          cases hmem
        refine ⟨String.ofList rname.reverse, ?_, ?_, ?_⟩
        · intro heq
          have hl := congrArg String.toList heq
          simp at hl
          exact hne hl
        · simpa using hnotmem
        · have hrev := congrArg List.reverse hr
          simpa using hrev
      · rintro ⟨name, hne, hmem, hcs⟩
        have hrev : cs.reverse = '\n' :: name.toList.reverse := by
          rw [hcs]
          simp
        rw [hr] at hrev
        obtain ⟨-, rfl⟩ := List.cons.inj hrev
        refine ⟨?_, ?_⟩
        · intro hemp
          have hl : name.toList = [] := by simpa using hemp
          exact hne (String.toList_inj.mp hl)
        · cases hct : name.toList.reverse.contains '\n' with
          | false => rfl
          | true =>
            have hm : '\n' ∈ name.toList := by simpa using List.contains_iff_mem.mp hct
            exact absurd hm hmem
    · split
      · rename_i r heq
        exact absurd (List.cons.inj heq).1 hc
      · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro name _ _ hcs
        have hrev : cs.reverse = '\n' :: name.toList.reverse := by
          rw [hcs]
          simp
        rw [hr] at hrev
        exact hc (List.cons.inj hrev).1

theorem prefix_singleFileLine_iff (pref s : String) :
    (pref.toList.isPrefixOf s.toList && isSingleFileLine (s.toList.drop pref.toList.length)) = true ↔
      ∃ name : String, name ≠ "" ∧ '\n' ∉ name.toList ∧ s = pref ++ name ++ "\n" := by
  simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, isSingleFileLine_iff]
  constructor
  · rintro ⟨⟨t, ht⟩, name, hne, hmem, hdrop⟩
    rw [← ht, List.drop_left] at hdrop
    subst hdrop
    refine ⟨name, hne, hmem, ?_⟩
    apply String.toList_inj.mp
    rw [← ht]
    simp [List.append_assoc]
  · rintro ⟨name, hne, hmem, rfl⟩
    refine ⟨⟨name.toList ++ ['\n'], ?_⟩, name, hne, hmem, ?_⟩
    · simp [List.append_assoc]
    · have hlist : (pref ++ name ++ "\n").toList = pref.toList ++ (name.toList ++ ['\n']) := by
        simp [List.append_assoc]
      rw [hlist, List.drop_left]

theorem sha256Matches_iff (expected : String) (out : IO.Process.Output) :
    sha256Matches expected out = true ↔
      out.exitCode = 0 ∧ Sha256OutputMatches expected out.stdout := by
  unfold sha256Matches
  dsimp only
  have hbs : ('\\' :: (expected ++ "  ").toList) = ("\\" ++ expected ++ "  ").toList := by
    simp [String.toList_append]
  have hlen : (expected ++ "  ").toList.length + 1 = ("\\" ++ expected ++ "  ").toList.length := by
    rw [← hbs]
    simp
  rw [hbs, hlen, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    prefix_singleFileLine_iff, prefix_singleFileLine_iff]
  unfold Sha256OutputMatches
  constructor
  · rintro ⟨hcode, ⟨name, hne, hmem, hs⟩ | ⟨name, hne, hmem, hs⟩⟩
    · exact ⟨hcode, name, hne, hmem, .inl hs⟩
    · exact ⟨hcode, name, hne, hmem, .inr hs⟩
  · rintro ⟨hcode, name, hne, hmem, hs | hs⟩
    · exact ⟨hcode, .inl ⟨name, hne, hmem, hs⟩⟩
    · exact ⟨hcode, .inr ⟨name, hne, hmem, hs⟩⟩

def Sha256Verified (target : NoCommentsTarget) (path : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ out : IO.Process.Output,
    (IO.Process.output (sha256RequestSpec target path) : IO IO.Process.Output) w = .ok out w' ∧
    out.exitCode = 0 ∧
    Sha256OutputMatches (expectedSha256Spec target) out.stdout

inductive VerifySha256Outcome (target : NoCommentsTarget) (path : System.FilePath)
    (w : ST.Internal.Void IO.RealWorld) : EST.Out IO.Error IO.RealWorld Unit → Prop where
  | verified (w' : ST.Internal.Void IO.RealWorld) :
      Sha256Verified target path w w' →
      VerifySha256Outcome target path w (.ok () w')
  | outputError (e : IO.Error) (w' : ST.Internal.Void IO.RealWorld) :
      (IO.Process.output (sha256RequestSpec target path) : IO IO.Process.Output) w = .error e w' →
      VerifySha256Outcome target path w (.error e w')
  | mismatch (out : IO.Process.Output) (e : IO.Error) (w' : ST.Internal.Void IO.RealWorld) :
      (IO.Process.output (sha256RequestSpec target path) : IO IO.Process.Output) w = .ok out w' →
      ¬ (out.exitCode = 0 ∧ Sha256OutputMatches (expectedSha256Spec target) out.stdout) →
      VerifySha256Outcome target path w (.error e w')

theorem verifySha256_outcome (target : NoCommentsTarget) (path : System.FilePath)
    (w : ST.Internal.Void IO.RealWorld) :
    VerifySha256Outcome target path w (verifySha256 target path w) := by
  unfold verifySha256
  rw [sha256Request_eq, target_sha256_eq]
  cases ho : (IO.Process.output (sha256RequestSpec target path) : IO IO.Process.Output) w with
  | error e w₁ =>
    rw [io_bind_error ho]
    exact .outputError e w₁ ho
  | ok out w₁ =>
    rw [io_bind_ok ho]
    cases hm : sha256Matches (expectedSha256Spec target) out with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hcode, hmatch⟩ := (sha256Matches_iff (expectedSha256Spec target) out).mp hm
      exact .verified w₁ ⟨out, ho, hcode, hmatch⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (out.exitCode = 0 ∧ Sha256OutputMatches (expectedSha256Spec target) out.stdout) := by
        intro h
        have ht := (sha256Matches_iff (expectedSha256Spec target) out).mpr h
        rw [hm] at ht
        cases ht
      exact .mismatch out _ w₁ ho hnot

theorem verifySha256_ok (target : NoCommentsTarget) (path : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : verifySha256 target path w = .ok () w') :
    Sha256Verified target path w w' := by
  have ho := verifySha256_outcome target path w
  rw [h] at ho
  cases ho with
  | verified _ hv => exact hv

theorem samePath_iff (a b : System.FilePath) :
    samePath a b = true ↔ a.isAbsolute = b.isAbsolute ∧ pathParts a = pathParts b := by
  simp [samePath]

theorem symlinkType?_some (p : System.FilePath) (t : IO.FS.FileType) (w w' : ST.Internal.Void IO.RealWorld)
    (h : symlinkType? p w = .ok (some t) w') :
    ∃ m : IO.FS.Metadata, p.symlinkMetadata w = .ok m w' ∧ m.type = t := by
  unfold symlinkType? at h
  cases hm : p.symlinkMetadata w with
  | ok m w₁ =>
    have hbody : (do let m ← p.symlinkMetadata; pure (some m.type) : IO (Option IO.FS.FileType)) w =
        .ok (some m.type) w₁ := by
      rw [io_bind_ok hm]
      rfl
    rw [io_tryCatch_ok hbody] at h
    obtain ⟨ht, rfl⟩ := EST.Out.ok.inj h
    exact ⟨m, rfl, Option.some.inj ht⟩
  | error e w₁ =>
    have hbody : (do let m ← p.symlinkMetadata; pure (some m.type) : IO (Option IO.FS.FileType)) w =
        .error e w₁ := by
      rw [io_bind_error hm]
    rw [io_tryCatch_error hbody] at h
    cases e <;> cases h

theorem symlinkType?_none (p : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (h : symlinkType? p w = .ok none w') :
    ∃ name code details, p.symlinkMetadata w = .error (.noFileOrDirectory name code details) w' := by
  unfold symlinkType? at h
  cases hm : p.symlinkMetadata w with
  | ok m w₁ =>
    have hbody : (do let m ← p.symlinkMetadata; pure (some m.type) : IO (Option IO.FS.FileType)) w =
        .ok (some m.type) w₁ := by
      rw [io_bind_ok hm]
      rfl
    rw [io_tryCatch_ok hbody] at h
    cases h
  | error e w₁ =>
    have hbody : (do let m ← p.symlinkMetadata; pure (some m.type) : IO (Option IO.FS.FileType)) w =
        .error e w₁ := by
      rw [io_bind_error hm]
    rw [io_tryCatch_error hbody] at h
    cases e with
    | noFileOrDirectory name code details =>
      obtain ⟨_, rfl⟩ := EST.Out.ok.inj h
      exact ⟨name, code, details, rfl⟩
    | _ => cases h

theorem requireExactRealPath_ok (label : String) (p real : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : requireExactRealPath label p w = .ok real w') :
    IO.FS.realPath p w = .ok real w' ∧
      real.isAbsolute = p.isAbsolute ∧ pathParts real = pathParts p := by
  unfold requireExactRealPath at h
  cases hr : IO.FS.realPath p w with
  | error e w₁ =>
    rw [io_bind_error hr] at h
    cases h
  | ok r w₁ =>
    rw [io_bind_ok hr] at h
    cases hs : samePath r p with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      cases h
    | true =>
      simp only [hs, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
      obtain ⟨habs, hparts⟩ := (samePath_iff r p).mp hs
      exact ⟨rfl, habs, hparts⟩

def SubdirEstablished (parent : System.FilePath) (name : String) (real : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ w₁,
    ((∃ m : IO.FS.Metadata, (parent / name).symlinkMetadata w = .ok m w₁ ∧ m.type = .dir) ∨
     (∃ path code details w₀,
        (parent / name).symlinkMetadata w = .error (.noFileOrDirectory path code details) w₀ ∧
        (IO.FS.createDir (parent / name) w₀ = .ok () w₁ ∨
         ∃ e w₂ m, IO.FS.createDir (parent / name) w₀ = .error e w₂ ∧
           (parent / name).symlinkMetadata w₂ = .ok m w₁ ∧ m.type = .dir))) ∧
    IO.FS.realPath (parent / name) w₁ = .ok real w' ∧
    real.isAbsolute = (parent / name).isAbsolute ∧
    pathParts real = pathParts (parent / name)

theorem ensureSubdir_ok (parent : System.FilePath) (name : String) (real : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : ensureSubdir parent name w = .ok real w') :
    SubdirEstablished parent name real w w' := by
  unfold ensureSubdir at h
  cases ht : symlinkType? (parent / name) w with
  | error e w₁ =>
    rw [io_bind_error ht] at h
    cases h
  | ok ot w₁ =>
    rw [io_bind_ok ht] at h
    cases ot with
    | some t =>
      cases t with
      | dir =>
        obtain ⟨m, hm, hmt⟩ := symlinkType?_some _ _ _ _ ht
        obtain ⟨hr, habs, hparts⟩ := requireExactRealPath_ok _ _ _ _ _ h
        exact ⟨w₁, .inl ⟨m, hm, hmt⟩, hr, habs, hparts⟩
      | file | symlink | other => cases h
    | none =>
      dsimp only at h
      obtain ⟨path, code, details, hno⟩ := symlinkType?_none _ _ _ ht
      cases hc : IO.FS.createDir (parent / name) w₁ with
      | ok u w₂ =>
        cases u
        rw [io_bind_ok (io_tryCatch_ok hc)] at h
        obtain ⟨hr, habs, hparts⟩ := requireExactRealPath_ok _ _ _ _ _ h
        exact ⟨w₂, .inr ⟨path, code, details, w₁, hno, .inl hc⟩, hr, habs, hparts⟩
      | error e w₂ =>
        rw [io_bind_tryCatch_error hc, io_bind_assoc] at h
        cases ht2 : symlinkType? (parent / name) w₂ with
        | error e2 w₃ =>
          rw [io_bind_error ht2] at h
          cases h
        | ok ot2 w₃ =>
          rw [io_bind_ok ht2] at h
          cases ot2 with
          | some t2 =>
            cases t2 with
            | dir =>
              dsimp only at h
              have hpure : (pure () : IO Unit) w₃ = .ok () w₃ := rfl
              rw [io_bind_ok hpure] at h
              obtain ⟨m, hm, hmt⟩ := symlinkType?_some _ _ _ _ ht2
              obtain ⟨hr, habs, hparts⟩ := requireExactRealPath_ok _ _ _ _ _ h
              exact ⟨w₃, .inr ⟨path, code, details, w₁, hno, .inr ⟨e, w₂, m, hc, hm, hmt⟩⟩, hr, habs, hparts⟩
            | file | symlink | other =>
              dsimp only at h
              have hthrow : (throw e : IO Unit) w₃ = .error e w₃ := rfl
              rw [io_bind_error hthrow] at h
              cases h
          | none =>
            dsimp only at h
            have hthrow : (throw e : IO Unit) w₃ = .error e w₃ := rfl
            rw [io_bind_error hthrow] at h
            cases h

def CacheDirEstablished (dir : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ root d1 d2 w₁ w₂ w₃,
    IO.FS.realPath "." w = .ok root w₁ ∧
    SubdirEstablished root ".cache" d1 w₁ w₂ ∧
    SubdirEstablished d1 "no-comments" d2 w₂ w₃ ∧
    SubdirEstablished d2 "v0.7.0" dir w₃ w'

theorem ensureNoCommentsCacheDir_ok (dir : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (h : ensureNoCommentsCacheDir w = .ok dir w') :
    CacheDirEstablished dir w w' := by
  unfold ensureNoCommentsCacheDir at h
  cases hr : IO.FS.realPath "." w with
  | error e w₁ =>
    rw [io_bind_error hr] at h
    cases h
  | ok root w₁ =>
    rw [io_bind_ok hr] at h
    cases h1 : ensureSubdir root ".cache" w₁ with
    | error e w₂ =>
      rw [io_bind_error h1] at h
      cases h
    | ok d1 w₂ =>
      rw [io_bind_ok h1] at h
      cases h2 : ensureSubdir d1 "no-comments" w₂ with
      | error e w₃ =>
        rw [io_bind_error h2] at h
        cases h
      | ok d2 w₃ =>
        rw [io_bind_ok h2] at h
        exact ⟨root, d1, d2, w₁, w₂, w₃, hr,
          ensureSubdir_ok _ _ _ _ _ h1,
          ensureSubdir_ok _ _ _ _ _ h2,
          ensureSubdir_ok _ _ _ _ _ h⟩

def stageCurlRequest (target : NoCommentsTarget) (tmpPath : System.FilePath) : IO.Process.SpawnArgs where
  cmd := "curl"
  args := #["-fsSL", "--retry", "3", "--retry-delay", "2", "-o", tmpPath.toString, target.url]
  stdin := .null

def StageDownloaded (target : NoCommentsTarget) (tmpPath : System.FilePath)
    (w w₄ : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ stream out w₁ w₂ w₃,
    IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .ok () w₁ ∧
    (IO.getStdout : IO IO.FS.Stream) w₁ = .ok stream w₂ ∧
    stream.flush w₂ = .ok () w₃ ∧
    (IO.Process.output (stageCurlRequest target tmpPath) : IO IO.Process.Output) w₃ = .ok out w₄ ∧
    out.exitCode = 0

def StagePreFailed (target : NoCommentsTarget) (tmpPath : System.FilePath) (e : IO.Error)
    (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .error e w' ∨
  (∃ w₁, IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .ok () w₁ ∧
    (IO.getStdout : IO IO.FS.Stream) w₁ = .error e w') ∨
  (∃ stream w₁ w₂,
    IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .ok () w₁ ∧
    (IO.getStdout : IO IO.FS.Stream) w₁ = .ok stream w₂ ∧
    stream.flush w₂ = .error e w') ∨
  (∃ stream w₁ w₂ w₃,
    IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .ok () w₁ ∧
    (IO.getStdout : IO IO.FS.Stream) w₁ = .ok stream w₂ ∧
    stream.flush w₂ = .ok () w₃ ∧
    (IO.Process.output (stageCurlRequest target tmpPath) : IO IO.Process.Output) w₃ = .error e w') ∨
  (∃ stream out w₁ w₂ w₃,
    IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w = .ok () w₁ ∧
    (IO.getStdout : IO IO.FS.Stream) w₁ = .ok stream w₂ ∧
    stream.flush w₂ = .ok () w₃ ∧
    (IO.Process.output (stageCurlRequest target tmpPath) : IO IO.Process.Output) w₃ = .ok out w' ∧
    out.exitCode ≠ 0)

inductive StageOutcome (target : NoCommentsTarget) (cachePath tmpPath : System.FilePath)
    (w : ST.Internal.Void IO.RealWorld) : EST.Out IO.Error IO.RealWorld Unit → Prop where
  | downloadFailed (e : IO.Error) (w' : ST.Internal.Void IO.RealWorld) :
      StagePreFailed target tmpPath e w w' →
      StageOutcome target cachePath tmpPath w (.error e w')
  | metadataError (e : IO.Error) (w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .error e w₅ →
      StageOutcome target cachePath tmpPath w (.error e w₅)
  | notRegularFile (meta_ : IO.FS.Metadata) (e : IO.Error) (w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type ≠ .file →
      StageOutcome target cachePath tmpPath w (.error e w₅)
  | realPathError (meta_ : IO.FS.Metadata) (e : IO.Error) (w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .error e w₆ →
      StageOutcome target cachePath tmpPath w (.error e w₆)
  | outsideCache (meta_ : IO.FS.Metadata) (realTmp : System.FilePath) (e : IO.Error)
      (w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      ¬ (realTmp.isAbsolute = tmpPath.isAbsolute ∧ pathParts realTmp = pathParts tmpPath) →
      StageOutcome target cachePath tmpPath w (.error e w₆)
  | sha256OutputError (meta_ : IO.FS.Metadata) (realTmp : System.FilePath) (e : IO.Error)
      (w₄ w₅ w₆ w₇ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      realTmp.isAbsolute = tmpPath.isAbsolute →
      pathParts realTmp = pathParts tmpPath →
      (IO.Process.output (sha256RequestSpec target realTmp) : IO IO.Process.Output) w₆ = .error e w₇ →
      StageOutcome target cachePath tmpPath w (.error e w₇)
  | sha256Mismatch (meta_ : IO.FS.Metadata) (realTmp : System.FilePath) (out : IO.Process.Output)
      (e : IO.Error) (w₄ w₅ w₆ w₇ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      realTmp.isAbsolute = tmpPath.isAbsolute →
      pathParts realTmp = pathParts tmpPath →
      (IO.Process.output (sha256RequestSpec target realTmp) : IO IO.Process.Output) w₆ = .ok out w₇ →
      ¬ (out.exitCode = 0 ∧ Sha256OutputMatches (expectedSha256Spec target) out.stdout) →
      StageOutcome target cachePath tmpPath w (.error e w₇)
  | chmodError (meta_ : IO.FS.Metadata) (realTmp : System.FilePath) (e : IO.Error)
      (w₄ w₅ w₆ w₇ w₈ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      realTmp.isAbsolute = tmpPath.isAbsolute →
      pathParts realTmp = pathParts tmpPath →
      Sha256Verified target realTmp w₆ w₇ →
      IO.setAccessRights realTmp executableRight w₇ = .error e w₈ →
      StageOutcome target cachePath tmpPath w (.error e w₈)
  | renameError (meta_ : IO.FS.Metadata) (realTmp : System.FilePath) (e : IO.Error)
      (w₄ w₅ w₆ w₇ w₈ w₉ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      realTmp.isAbsolute = tmpPath.isAbsolute →
      pathParts realTmp = pathParts tmpPath →
      Sha256Verified target realTmp w₆ w₇ →
      IO.setAccessRights realTmp executableRight w₇ = .ok () w₈ →
      IO.FS.rename realTmp cachePath w₈ = .error e w₉ →
      StageOutcome target cachePath tmpPath w (.error e w₉)
  | published (meta_ : IO.FS.Metadata) (realTmp : System.FilePath)
      (w₄ w₅ w₆ w₇ w₈ w₉ : ST.Internal.Void IO.RealWorld) :
      StageDownloaded target tmpPath w w₄ →
      tmpPath.symlinkMetadata w₄ = .ok meta_ w₅ →
      meta_.type = .file →
      IO.FS.realPath tmpPath w₅ = .ok realTmp w₆ →
      realTmp.isAbsolute = tmpPath.isAbsolute →
      pathParts realTmp = pathParts tmpPath →
      Sha256Verified target realTmp w₆ w₇ →
      IO.setAccessRights realTmp executableRight w₇ = .ok () w₈ →
      IO.FS.rename realTmp cachePath w₈ = .ok () w₉ →
      StageOutcome target cachePath tmpPath w (.ok () w₉)

theorem stageNoComments_outcome (target : NoCommentsTarget) (cachePath tmpPath : System.FilePath)
    (w : ST.Internal.Void IO.RealWorld) :
    StageOutcome target cachePath tmpPath w (stageNoComments target cachePath tmpPath w) := by
  unfold stageNoComments
  cases hp : IO.println s!"local gate: downloading {target.asset} ({noCommentsVersion})" w with
  | error e w₁ =>
    rw [io_bind_error hp]
    exact .downloadFailed e w₁ (.inl hp)
  | ok u w₁ =>
    cases u
    rw [io_bind_ok hp]
    cases hg : (IO.getStdout : IO IO.FS.Stream) w₁ with
    | error e w₂ =>
      rw [io_bind_error hg]
      exact .downloadFailed e w₂ (.inr (.inl ⟨w₁, hp, hg⟩))
    | ok stream w₂ =>
      rw [io_bind_ok hg]
      cases hf : stream.flush w₂ with
      | error e w₃ =>
        rw [io_bind_error hf]
        exact .downloadFailed e w₃ (.inr (.inr (.inl ⟨stream, w₁, w₂, hp, hg, hf⟩)))
      | ok u w₃ =>
        cases u
        rw [io_bind_ok hf]
        change StageOutcome target cachePath tmpPath w
          ((IO.Process.output (stageCurlRequest target tmpPath) >>= _) w₃)
        cases hc : (IO.Process.output (stageCurlRequest target tmpPath) : IO IO.Process.Output) w₃ with
        | error e w₄ =>
          rw [io_bind_error hc]
          exact .downloadFailed e w₄ (.inr (.inr (.inr (.inl ⟨stream, w₁, w₂, w₃, hp, hg, hf, hc⟩))))
        | ok out w₄ =>
          rw [io_bind_ok hc]
          by_cases hcode : out.exitCode = 0
          · have hne : (out.exitCode != 0) = false := by simp [hcode]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have hdl : StageDownloaded target tmpPath w w₄ := ⟨stream, out, w₁, w₂, w₃, hp, hg, hf, hc, hcode⟩
            cases hm : tmpPath.symlinkMetadata w₄ with
            | error e w₅ =>
              rw [io_bind_error hm]
              exact .metadataError e w₄ w₅ hdl hm
            | ok meta_ w₅ =>
              rw [io_bind_ok hm]
              cases htype : meta_.type with
              | dir =>
                have hne : (IO.FS.FileType.dir != IO.FS.FileType.file) = true := rfl
                simp only [hne, ↓reduceIte]
                exact .notRegularFile meta_ _ w₄ w₅ hdl hm (by simp [htype])
              | symlink =>
                have hne : (IO.FS.FileType.symlink != IO.FS.FileType.file) = true := rfl
                simp only [hne, ↓reduceIte]
                exact .notRegularFile meta_ _ w₄ w₅ hdl hm (by simp [htype])
              | other =>
                have hne : (IO.FS.FileType.other != IO.FS.FileType.file) = true := rfl
                simp only [hne, ↓reduceIte]
                exact .notRegularFile meta_ _ w₄ w₅ hdl hm (by simp [htype])
              | file =>
                have hfile : (IO.FS.FileType.file != IO.FS.FileType.file) = false := rfl
                simp only [hfile, Bool.false_eq_true, ↓reduceIte]
                unfold requireExactRealPath
                rw [io_bind_assoc]
                cases hreal : IO.FS.realPath tmpPath w₅ with
                | error e w₆ =>
                  rw [io_bind_error hreal]
                  exact .realPathError meta_ e w₄ w₅ w₆ hdl hm htype hreal
                | ok realTmp w₆ =>
                  rw [io_bind_ok hreal]
                  cases hsame : samePath realTmp tmpPath with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [io_bind_throw]
                    have hnot : ¬ (realTmp.isAbsolute = tmpPath.isAbsolute ∧ pathParts realTmp = pathParts tmpPath) := by
                      intro hs
                      have ht := (samePath_iff realTmp tmpPath).mpr hs
                      rw [hsame] at ht
                      cases ht
                    exact .outsideCache meta_ realTmp _ w₄ w₅ w₆ hdl hm htype hreal hnot
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨habs, hparts⟩ := (samePath_iff realTmp tmpPath).mp hsame
                    have hpure : (pure realTmp : IO System.FilePath) w₆ = .ok realTmp w₆ := rfl
                    rw [io_bind_ok hpure]
                    have hv := verifySha256_outcome target realTmp w₆
                    cases hveq : verifySha256 target realTmp w₆ with
                    | error e w₇ =>
                      rw [io_bind_error hveq]
                      rw [hveq] at hv
                      cases hv with
                      | outputError _ _ ho =>
                        exact .sha256OutputError meta_ realTmp e w₄ w₅ w₆ w₇ hdl hm htype hreal habs hparts ho
                      | mismatch hout _ _ ho hnot =>
                        exact .sha256Mismatch meta_ realTmp hout e w₄ w₅ w₆ w₇ hdl hm htype hreal habs hparts ho hnot
                    | ok u w₇ =>
                      cases u
                      rw [io_bind_ok hveq]
                      rw [hveq] at hv
                      cases hv with
                      | verified _ hsha =>
                        cases hch : IO.setAccessRights realTmp executableRight w₇ with
                        | error e w₈ =>
                          rw [io_bind_error hch]
                          exact .chmodError meta_ realTmp e w₄ w₅ w₆ w₇ w₈ hdl hm htype hreal habs hparts hsha hch
                        | ok u w₈ =>
                          cases u
                          rw [io_bind_ok hch]
                          cases hren : IO.FS.rename realTmp cachePath w₈ with
                          | error e w₉ =>
                            exact .renameError meta_ realTmp e w₄ w₅ w₆ w₇ w₈ w₉ hdl hm htype hreal habs hparts hsha hch hren
                          | ok u w₉ =>
                            cases u
                            exact .published meta_ realTmp w₄ w₅ w₆ w₇ w₈ w₉ hdl hm htype hreal habs hparts hsha hch hren
          · have hne : (out.exitCode != 0) = true := by simp [hcode]
            simp only [hne, ↓reduceIte]
            exact .downloadFailed _ w₄ (.inr (.inr (.inr (.inr ⟨stream, out, w₁, w₂, w₃, hp, hg, hf, hc, hcode⟩))))

theorem stageNoComments_ok (target : NoCommentsTarget) (cachePath tmpPath : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : stageNoComments target cachePath tmpPath w = .ok () w') :
    ∃ realTmp meta_ w₁ w₂ w₃ w₄ w₅,
      tmpPath.symlinkMetadata w₁ = .ok meta_ w₂ ∧
      meta_.type = .file ∧
      IO.FS.realPath tmpPath w₂ = .ok realTmp w₃ ∧
      realTmp.isAbsolute = tmpPath.isAbsolute ∧
      pathParts realTmp = pathParts tmpPath ∧
      Sha256Verified target realTmp w₃ w₄ ∧
      IO.setAccessRights realTmp executableRight w₄ = .ok () w₅ ∧
      IO.FS.rename realTmp cachePath w₅ = .ok () w' := by
  have ho := stageNoComments_outcome target cachePath tmpPath w
  rw [h] at ho
  cases ho with
  | published meta_ realTmp w₄ w₅ w₆ w₇ w₈ _ _ hm htype hreal habs hparts hsha hch hren =>
    exact ⟨realTmp, meta_, w₄, w₅, w₆, w₇, w₈, hm, htype, hreal, habs, hparts, hsha, hch, hren⟩

theorem downloadNoComments_ok (target : NoCommentsTarget) (cacheDir outPath : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : downloadNoComments target cacheDir w = .ok outPath w') :
    outPath = cacheDir / target.asset ∧
      ∃ (pid : UInt32) (realTmp : System.FilePath) (meta_ : IO.FS.Metadata)
        (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld),
        let tmpPath := cacheDir / s!"{target.asset}.download.{pid}"
        tmpPath.symlinkMetadata w₁ = .ok meta_ w₂ ∧
        meta_.type = .file ∧
        IO.FS.realPath tmpPath w₂ = .ok realTmp w₃ ∧
        realTmp.isAbsolute = tmpPath.isAbsolute ∧
        pathParts realTmp = pathParts tmpPath ∧
        Sha256Verified target realTmp w₃ w₄ ∧
        IO.setAccessRights realTmp executableRight w₄ = .ok () w₅ ∧
        IO.FS.rename realTmp (cacheDir / target.asset) w₅ = .ok () w₆ := by
  unfold downloadNoComments at h
  dsimp only at h
  cases hp : (IO.Process.getPID : IO UInt32) w with
  | error e w₁ =>
    rw [io_bind_error hp] at h
    cases h
  | ok pid w₁ =>
    rw [io_bind_ok hp] at h
    cases hs : symlinkType? (cacheDir / s!"{target.asset}.download.{pid}") w₁ with
    | error e w₂ =>
      rw [io_bind_error hs] at h
      cases h
    | ok ot w₂ =>
      rw [io_bind_ok hs] at h
      have hbody : ∀ w₃,
          ((do
              try
                stageNoComments target (cacheDir / target.asset) (cacheDir / s!"{target.asset}.download.{pid}")
              finally
                match ← symlinkType? (cacheDir / s!"{target.asset}.download.{pid}") with
                | some .file => IO.FS.removeFile (cacheDir / s!"{target.asset}.download.{pid}")
                | _ => pure ()
              pure (cacheDir / target.asset)) : IO System.FilePath) w₃ = .ok outPath w' →
          outPath = cacheDir / target.asset ∧
            ∃ (pid : UInt32) (realTmp : System.FilePath) (meta_ : IO.FS.Metadata)
              (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld),
              let tmpPath := cacheDir / s!"{target.asset}.download.{pid}"
              tmpPath.symlinkMetadata w₁ = .ok meta_ w₂ ∧
              meta_.type = .file ∧
              IO.FS.realPath tmpPath w₂ = .ok realTmp w₃ ∧
              realTmp.isAbsolute = tmpPath.isAbsolute ∧
              pathParts realTmp = pathParts tmpPath ∧
              Sha256Verified target realTmp w₃ w₄ ∧
              IO.setAccessRights realTmp executableRight w₄ = .ok () w₅ ∧
              IO.FS.rename realTmp (cacheDir / target.asset) w₅ = .ok () w₆ := by
        intro w₃ h₃
        cases htf : (tryFinally
            (stageNoComments target (cacheDir / target.asset) (cacheDir / s!"{target.asset}.download.{pid}"))
            (do
              match ← symlinkType? (cacheDir / s!"{target.asset}.download.{pid}") with
              | some .file => IO.FS.removeFile (cacheDir / s!"{target.asset}.download.{pid}")
              | _ => pure ())) w₃ with
        | error e w₄ =>
          rw [io_bind_error htf] at h₃
          cases h₃
        | ok u w₄ =>
          cases u
          rw [io_bind_ok htf] at h₃
          obtain ⟨hout, -⟩ := EST.Out.ok.inj h₃
          obtain ⟨w₅, hst, -⟩ := finally_ok htf
          obtain ⟨realTmp, meta_, a, b, c, d, e, hm, htype, hreal, habs, hparts, hsha, hch, hren⟩ :=
            stageNoComments_ok target (cacheDir / target.asset) _ w₃ w₅ hst
          exact ⟨hout.symm, pid, realTmp, meta_, a, b, c, d, e, w₅, hm, htype, hreal, habs, hparts, hsha, hch, hren⟩
      cases ot with
      | none =>
        dsimp only at h
        exact hbody w₂ h
      | some t =>
        cases t with
        | file =>
          dsimp only at h
          cases hrm : IO.FS.removeFile (cacheDir / s!"{target.asset}.download.{pid}") w₂ with
          | error e w₃ =>
            rw [io_bind_error hrm] at h
            cases h
          | ok u w₃ =>
            cases u
            rw [io_bind_ok hrm] at h
            exact hbody w₃ h
        | dir | symlink | other =>
          dsimp only at h
          have hthrow : (throw (IO.userError s!"local gate: download staging path is not a regular file: {cacheDir / s!"{target.asset}.download.{pid}"}") : IO Unit) w₂ =
              .error (IO.userError s!"local gate: download staging path is not a regular file: {cacheDir / s!"{target.asset}.download.{pid}"}") w₂ := rfl
          rw [io_bind_error hthrow] at h
          cases h

theorem resolveCachedNoCommentsBin_ok (target : NoCommentsTarget) (binPath : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : resolveCachedNoCommentsBin target w = .ok binPath w') :
    ∃ cacheDir w₁,
      CacheDirEstablished cacheDir w w₁ ∧
      ((∃ m w₂, (cacheDir / target.asset).symlinkMetadata w₁ = .ok m w₂ ∧ m.type = .file ∧
          IO.FS.realPath (cacheDir / target.asset) w₂ = .ok binPath w' ∧
          binPath.isAbsolute = (cacheDir / target.asset).isAbsolute ∧
          pathParts binPath = pathParts (cacheDir / target.asset)) ∨
       (∃ path code details w₂,
          (cacheDir / target.asset).symlinkMetadata w₁ = .error (.noFileOrDirectory path code details) w₂ ∧
          downloadNoComments target cacheDir w₂ = .ok binPath w')) := by
  unfold resolveCachedNoCommentsBin at h
  cases hd : ensureNoCommentsCacheDir w with
  | error e w₁ =>
    rw [io_bind_error hd] at h
    cases h
  | ok cacheDir w₁ =>
    rw [io_bind_ok hd] at h
    have hcd := ensureNoCommentsCacheDir_ok cacheDir w w₁ hd
    cases hs : symlinkType? (cacheDir / target.asset) w₁ with
    | error e w₂ =>
      rw [io_bind_error hs] at h
      cases h
    | ok ot w₂ =>
      rw [io_bind_ok hs] at h
      cases ot with
      | some t =>
        cases t with
        | file =>
          obtain ⟨m, hm, hmt⟩ := symlinkType?_some _ _ _ _ hs
          obtain ⟨hr, habs, hparts⟩ := requireExactRealPath_ok _ _ _ _ _ h
          exact ⟨cacheDir, w₁, hcd, .inl ⟨m, w₂, hm, hmt, hr, habs, hparts⟩⟩
        | dir | symlink | other => cases h
      | none =>
        obtain ⟨path, code, details, hno⟩ := symlinkType?_none _ _ _ hs
        exact ⟨cacheDir, w₁, hcd, .inr ⟨path, code, details, w₂, hno, h⟩⟩

theorem resolveNoCommentsBin_ok (target : NoCommentsTarget) (binPath : System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) (h : resolveNoCommentsBin target w = .ok binPath w') :
    (∃ raw, (IO.getEnv "NO_COMMENTS_BIN" : IO (Option String)) w = .ok (some raw) w' ∧
        raw ≠ "" ∧ binPath = System.FilePath.mk raw) ∨
    (∃ w₁,
        (IO.getEnv "NO_COMMENTS_BIN" : IO (Option String)) w = .ok none w₁ ∧
        resolveCachedNoCommentsBin target w₁ = .ok binPath w') := by
  unfold resolveNoCommentsBin at h
  cases he : (IO.getEnv "NO_COMMENTS_BIN" : IO (Option String)) w with
  | error e w₁ =>
    rw [io_bind_error he] at h
    cases h
  | ok opt w₁ =>
    rw [io_bind_ok he] at h
    cases opt with
    | none => exact .inr ⟨w₁, rfl, h⟩
    | some raw =>
      by_cases hne : raw = ""
      · subst hne
        have ht : (("" == "") : Bool) = true := rfl
        simp only [ht, ↓reduceIte] at h
        cases h
      · have hf : (raw == "") = false := by simp [hne]
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj h
        exact .inl ⟨raw, rfl, hne, rfl⟩

theorem resolveNoCommentsBin_override (target : NoCommentsTarget) (raw : String)
    (w w₁ : ST.Internal.Void IO.RealWorld)
    (h : (IO.getEnv "NO_COMMENTS_BIN" : IO (Option String)) w = .ok (some raw) w₁)
    (hne : raw ≠ "") :
    resolveNoCommentsBin target w = .ok (System.FilePath.mk raw) w₁ := by
  unfold resolveNoCommentsBin
  rw [io_bind_ok h]
  have hf : (raw == "") = false := by simp [hne]
  simp only [hf, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem resolveNoCommentsBin_empty (target : NoCommentsTarget)
    (w w₁ : ST.Internal.Void IO.RealWorld)
    (h : (IO.getEnv "NO_COMMENTS_BIN" : IO (Option String)) w = .ok (some "") w₁) :
    resolveNoCommentsBin target w = .error (IO.userError "local gate: NO_COMMENTS_BIN is empty") w₁ := by
  unfold resolveNoCommentsBin
  rw [io_bind_ok h]
  rfl

def noCommentsRequestSpec (bin : System.FilePath) (baseRef : String) : IO.Process.SpawnArgs where
  cmd := bin.toString
  args := (noCommentsArgsSpec baseRef).toArray
  cwd := some (System.FilePath.mk ".")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", none), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", none)]

theorem noCommentsRequest_eq (bin : System.FilePath) (baseRef : String) :
    noCommentsRequest bin baseRef = noCommentsRequestSpec bin baseRef := by
  rfl

def NoCommentsRan (bin : System.FilePath) (baseRef : String) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ w₁, ∃ child : IO.Process.Child (noCommentsRequestSpec bin baseRef).toStdioConfig,
    IO.Process.spawn (noCommentsRequestSpec bin baseRef) w = .ok child w₁ ∧
      child.wait w₁ = .ok code w'

theorem runNoCommentsStep_ran (bin : System.FilePath) (baseRef : String) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runNoCommentsStep bin baseRef w = .ok code w') :
    NoCommentsRan bin baseRef code w w' := by
  unfold runNoCommentsStep at h
  change ((IO.Process.spawn (noCommentsRequestSpec bin baseRef)) >>= IO.Process.Child.wait) w = .ok code w' at h
  cases hs : IO.Process.spawn (noCommentsRequestSpec bin baseRef) w with
  | error e w₁ =>
    rw [io_bind_error hs] at h
    cases h
  | ok child w₁ =>
    rw [io_bind_ok hs] at h
    exact ⟨w₁, child, hs, h⟩

def NoCommentsGateRan (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath) (meta_ : IO.FS.Metadata)
    (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld),
    hostNoCommentsTarget? = some target ∧
    NoCommentsBaseRefResolved baseRef w w₁ ∧
    resolveNoCommentsBin target w₁ = .ok binPath w₂ ∧
    binPath.metadata w₂ = .ok meta_ w₃ ∧
    meta_.type = .file ∧
    IO.FS.realPath binPath w₃ = .ok realBin w₄ ∧
    announceNoComments baseRef w₄ = .ok () w₅ ∧
    Sha256Verified target realBin w₅ w₆ ∧
    NoCommentsRan realBin baseRef code w₆ w'

inductive NoCommentsOutcome (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld UInt32 → Prop where
  | unsupportedPlatform (e : IO.Error) :
      hostNoCommentsTarget? = none →
      NoCommentsOutcome w (.error e w)
  | baseRefError (target : NoCommentsTarget) (e : IO.Error) (w₁ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      ResolveBaseRefOutcome w (.error e w₁) →
      NoCommentsOutcome w (.error e w₁)
  | resolveError (target : NoCommentsTarget) (baseRef : String) (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .error e w₂ →
      NoCommentsOutcome w (.error e w₂)
  | metadataError (target : NoCommentsTarget) (baseRef : String) (binPath : System.FilePath) (e : IO.Error)
      (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .error e w₃ →
      NoCommentsOutcome w (.error e w₃)
  | notRegularFile (target : NoCommentsTarget) (baseRef : String) (binPath : System.FilePath)
      (meta_ : IO.FS.Metadata) (e : IO.Error) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type ≠ .file →
      NoCommentsOutcome w (.error e w₃)
  | realPathError (target : NoCommentsTarget) (baseRef : String) (binPath : System.FilePath)
      (meta_ : IO.FS.Metadata) (e : IO.Error) (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .error e w₄ →
      NoCommentsOutcome w (.error e w₄)
  | announceError (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath)
      (meta_ : IO.FS.Metadata) (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .ok realBin w₄ →
      announceNoComments baseRef w₄ = .error e w₅ →
      NoCommentsOutcome w (.error e w₅)
  | sha256OutputError (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath)
      (meta_ : IO.FS.Metadata) (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .ok realBin w₄ →
      announceNoComments baseRef w₄ = .ok () w₅ →
      (IO.Process.output (sha256RequestSpec target realBin) : IO IO.Process.Output) w₅ = .error e w₆ →
      NoCommentsOutcome w (.error e w₆)
  | sha256Mismatch (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath)
      (meta_ : IO.FS.Metadata) (out : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .ok realBin w₄ →
      announceNoComments baseRef w₄ = .ok () w₅ →
      (IO.Process.output (sha256RequestSpec target realBin) : IO IO.Process.Output) w₅ = .ok out w₆ →
      ¬ (out.exitCode = 0 ∧ Sha256OutputMatches (expectedSha256Spec target) out.stdout) →
      NoCommentsOutcome w (.error e w₆)
  | spawnError (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath)
      (meta_ : IO.FS.Metadata) (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .ok realBin w₄ →
      announceNoComments baseRef w₄ = .ok () w₅ →
      Sha256Verified target realBin w₅ w₆ →
      IO.Process.spawn (noCommentsRequestSpec realBin baseRef) w₆ = .error e w₇ →
      NoCommentsOutcome w (.error e w₇)
  | waitError (target : NoCommentsTarget) (baseRef : String) (binPath realBin : System.FilePath)
      (meta_ : IO.FS.Metadata)
      (child : IO.Process.Child (noCommentsRequestSpec realBin baseRef).toStdioConfig)
      (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ : ST.Internal.Void IO.RealWorld) :
      hostNoCommentsTarget? = some target →
      NoCommentsBaseRefResolved baseRef w w₁ →
      resolveNoCommentsBin target w₁ = .ok binPath w₂ →
      binPath.metadata w₂ = .ok meta_ w₃ →
      meta_.type = .file →
      IO.FS.realPath binPath w₃ = .ok realBin w₄ →
      announceNoComments baseRef w₄ = .ok () w₅ →
      Sha256Verified target realBin w₅ w₆ →
      IO.Process.spawn (noCommentsRequestSpec realBin baseRef) w₆ = .ok child w₇ →
      child.wait w₇ = .error e w₈ →
      NoCommentsOutcome w (.error e w₈)
  | ran (code : UInt32) (w' : ST.Internal.Void IO.RealWorld) :
      NoCommentsGateRan code w w' →
      NoCommentsOutcome w (.ok code w')

theorem runNoComments_outcome (w : ST.Internal.Void IO.RealWorld) :
    NoCommentsOutcome w (runNoComments w) := by
  unfold runNoComments
  cases ht : hostNoCommentsTarget? with
  | none =>
    dsimp only
    exact .unsupportedPlatform _ ht
  | some target =>
    dsimp only
    have hbo := resolveNoCommentsBaseRef_outcome w
    cases hbase : resolveNoCommentsBaseRef w with
    | error e w₁ =>
      rw [io_bind_error hbase]
      rw [hbase] at hbo
      exact .baseRefError target e w₁ ht hbo
    | ok baseRef w₁ =>
      rw [io_bind_ok hbase]
      rw [hbase] at hbo
      cases hbo with
      | resolved _ _ hbr =>
        cases hres : resolveNoCommentsBin target w₁ with
        | error e w₂ =>
          rw [io_bind_error hres]
          exact .resolveError target baseRef e w₁ w₂ ht hbr hres
        | ok binPath w₂ =>
          rw [io_bind_ok hres]
          cases hmeta : binPath.metadata w₂ with
          | error e w₃ =>
            rw [io_bind_error hmeta]
            exact .metadataError target baseRef binPath e w₁ w₂ w₃ ht hbr hres hmeta
          | ok meta_ w₃ =>
            rw [io_bind_ok hmeta]
            cases htype : meta_.type with
            | dir =>
              have hne : (IO.FS.FileType.dir == IO.FS.FileType.file) = false := rfl
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact .notRegularFile target baseRef binPath meta_ _ w₁ w₂ w₃ ht hbr hres hmeta (by simp [htype])
            | symlink =>
              have hne : (IO.FS.FileType.symlink == IO.FS.FileType.file) = false := rfl
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact .notRegularFile target baseRef binPath meta_ _ w₁ w₂ w₃ ht hbr hres hmeta (by simp [htype])
            | other =>
              have hne : (IO.FS.FileType.other == IO.FS.FileType.file) = false := rfl
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              exact .notRegularFile target baseRef binPath meta_ _ w₁ w₂ w₃ ht hbr hres hmeta (by simp [htype])
            | file =>
              have hfile : (IO.FS.FileType.file == IO.FS.FileType.file) = true := rfl
              simp only [hfile, ↓reduceIte]
              cases hreal : IO.FS.realPath binPath w₃ with
              | error e w₄ =>
                rw [io_bind_error hreal]
                exact .realPathError target baseRef binPath meta_ e w₁ w₂ w₃ w₄ ht hbr hres hmeta htype hreal
              | ok realBin w₄ =>
                rw [io_bind_ok hreal]
                cases hann : announceNoComments baseRef w₄ with
                | error e w₅ =>
                  rw [io_bind_error hann]
                  exact .announceError target baseRef binPath realBin meta_ e w₁ w₂ w₃ w₄ w₅ ht hbr hres hmeta htype
                    hreal hann
                | ok u w₅ =>
                  cases u
                  rw [io_bind_ok hann]
                  have hv := verifySha256_outcome target realBin w₅
                  cases hveq : verifySha256 target realBin w₅ with
                  | error e w₆ =>
                    rw [io_bind_error hveq]
                    rw [hveq] at hv
                    cases hv with
                    | outputError _ _ ho =>
                      exact .sha256OutputError target baseRef binPath realBin meta_ e w₁ w₂ w₃ w₄ w₅ w₆
                        ht hbr hres hmeta htype hreal hann ho
                    | mismatch out _ _ ho hnot =>
                      exact .sha256Mismatch target baseRef binPath realBin meta_ out e w₁ w₂ w₃ w₄ w₅ w₆
                        ht hbr hres hmeta htype hreal hann ho hnot
                  | ok u w₆ =>
                    cases u
                    rw [io_bind_ok hveq]
                    rw [hveq] at hv
                    cases hv with
                    | verified _ hsha =>
                      unfold runNoCommentsStep
                      change ((IO.Process.spawn (noCommentsRequestSpec realBin baseRef)) >>= IO.Process.Child.wait) w₆ |>
                        NoCommentsOutcome w
                      cases hsp : IO.Process.spawn (noCommentsRequestSpec realBin baseRef) w₆ with
                      | error e w₇ =>
                        rw [io_bind_error hsp]
                        exact .spawnError target baseRef binPath realBin meta_ e w₁ w₂ w₃ w₄ w₅ w₆ w₇
                          ht hbr hres hmeta htype hreal hann hsha hsp
                      | ok child w₇ =>
                        rw [io_bind_ok hsp]
                        cases hwt : child.wait w₇ with
                        | error e w₈ =>
                          exact .waitError target baseRef binPath realBin meta_ child e w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈
                            ht hbr hres hmeta htype hreal hann hsha hsp hwt
                        | ok code w₈ =>
                          exact .ran code w₈
                            ⟨target, baseRef, binPath, realBin, meta_, w₁, w₂, w₃, w₄, w₅, w₆,
                              ht, hbr, hres, hmeta, htype, hreal, hann, hsha, ⟨w₇, child, hsp, hwt⟩⟩

theorem runNoComments_ok (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runNoComments w = .ok code w') :
    NoCommentsGateRan code w w' := by
  have ho := runNoComments_outcome w
  rw [h] at ho
  cases ho with
  | ran _ _ hgate => exact hgate

theorem runNoComments_zero (w w' : ST.Internal.Void IO.RealWorld) (h : runNoComments w = .ok 0 w') :
    NoCommentsGateRan 0 w w' :=
  runNoComments_ok 0 w w' h

def requiredQueryRequestSpec : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["query", "--json", "@/RegulaSpecification:modules"]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", none), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", none)]

def requiredCheckRequestSpec (builtPath : System.FilePath) : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["env", "lean", "-DwarningAsError=true", "--run", "RequiredGate.lean"]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", none), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", some builtPath.toString)]

theorem requiredQueryRequest_eq : requiredQueryRequest = requiredQueryRequestSpec := by rfl

theorem requiredCheckRequest_eq (builtPath : System.FilePath) :
    requiredCheckRequest builtPath = requiredCheckRequestSpec builtPath := by rfl

def RequiredCheckRan (builtPath : System.FilePath) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ w₁, ∃ child : IO.Process.Child (requiredCheckRequestSpec builtPath).toStdioConfig,
    IO.Process.spawn (requiredCheckRequestSpec builtPath) w = .ok child w₁ ∧
      child.wait w₁ = .ok code w'

theorem runRequiredCheckStep_ran (builtPath : System.FilePath) (code : UInt32)
    (w w' : ST.Internal.Void IO.RealWorld) (h : runRequiredCheckStep builtPath w = .ok code w') :
    RequiredCheckRan builtPath code w w' := by
  unfold runRequiredCheckStep at h
  change ((IO.Process.spawn (requiredCheckRequestSpec builtPath)) >>= IO.Process.Child.wait) w = .ok code w' at h
  cases hs : IO.Process.spawn (requiredCheckRequestSpec builtPath) w with
  | error e w₁ =>
    rw [io_bind_error hs] at h
    cases h
  | ok child w₁ =>
    rw [io_bind_ok hs] at h
    exact ⟨w₁, child, hs, h⟩

def RequiredTheoremsRan (target : String) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ (realTarget : System.FilePath) (out : IO.Process.Output) (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld),
    let builtPath := realTarget / "specification-built-modules.json"
    IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ ∧
    announceRequiredQuery w₁ = .ok () w₂ ∧
    (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ ∧
    out.exitCode = 0 ∧
    IO.FS.writeFile builtPath out.stdout w₃ = .ok () w₄ ∧
    announceRequiredCheck w₄ = .ok () w₅ ∧
    RequiredCheckRan builtPath code w₅ w'

inductive RequiredTheoremsOutcome (target : String) (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld UInt32 → Prop where
  | realPathError (e : IO.Error) (w₁ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .error e w₁ →
      RequiredTheoremsOutcome target w (.error e w₁)
  | announceQueryError (realTarget : System.FilePath) (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .error e w₂ →
      RequiredTheoremsOutcome target w (.error e w₂)
  | queryOutputError (realTarget : System.FilePath) (e : IO.Error) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .error e w₃ →
      RequiredTheoremsOutcome target w (.error e w₃)
  | queryFailed (realTarget : System.FilePath) (out : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ →
      out.exitCode ≠ 0 →
      RequiredTheoremsOutcome target w (.error e w₃)
  | writeError (realTarget : System.FilePath) (out : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ →
      out.exitCode = 0 →
      IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout w₃ = .error e w₄ →
      RequiredTheoremsOutcome target w (.error e w₄)
  | announceCheckError (realTarget : System.FilePath) (out : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ →
      out.exitCode = 0 →
      IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout w₃ = .ok () w₄ →
      announceRequiredCheck w₄ = .error e w₅ →
      RequiredTheoremsOutcome target w (.error e w₅)
  | spawnError (realTarget : System.FilePath) (out : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ w₅ w₆ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ →
      out.exitCode = 0 →
      IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout w₃ = .ok () w₄ →
      announceRequiredCheck w₄ = .ok () w₅ →
      IO.Process.spawn (requiredCheckRequestSpec (realTarget / "specification-built-modules.json")) w₅ = .error e w₆ →
      RequiredTheoremsOutcome target w (.error e w₆)
  | waitError (realTarget : System.FilePath) (out : IO.Process.Output)
      (child : IO.Process.Child (requiredCheckRequestSpec (realTarget / "specification-built-modules.json")).toStdioConfig)
      (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ST.Internal.Void IO.RealWorld) :
      IO.FS.realPath (System.FilePath.mk target) w = .ok realTarget w₁ →
      announceRequiredQuery w₁ = .ok () w₂ →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok out w₃ →
      out.exitCode = 0 →
      IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout w₃ = .ok () w₄ →
      announceRequiredCheck w₄ = .ok () w₅ →
      IO.Process.spawn (requiredCheckRequestSpec (realTarget / "specification-built-modules.json")) w₅ = .ok child w₆ →
      child.wait w₆ = .error e w₇ →
      RequiredTheoremsOutcome target w (.error e w₇)
  | ran (code : UInt32) (w' : ST.Internal.Void IO.RealWorld) :
      RequiredTheoremsRan target code w w' →
      RequiredTheoremsOutcome target w (.ok code w')

theorem runRequiredTheorems_outcome (target : String) (w : ST.Internal.Void IO.RealWorld) :
    RequiredTheoremsOutcome target w (runRequiredTheorems target w) := by
  unfold runRequiredTheorems
  rw [requiredQueryRequest_eq]
  cases hr : IO.FS.realPath (System.FilePath.mk target) w with
  | error e w₁ =>
    rw [io_bind_error hr]
    exact .realPathError e w₁ hr
  | ok realTarget w₁ =>
    rw [io_bind_ok hr]
    cases haq : announceRequiredQuery w₁ with
    | error e w₂ =>
      rw [io_bind_error haq]
      exact .announceQueryError realTarget e w₁ w₂ hr haq
    | ok u w₂ =>
      cases u
      rw [io_bind_ok haq]
      cases hq : (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ with
      | error e w₃ =>
        rw [io_bind_error hq]
        exact .queryOutputError realTarget e w₁ w₂ w₃ hr haq hq
      | ok out w₃ =>
        rw [io_bind_ok hq]
        by_cases hzero : out.exitCode = 0
        · have hne : (out.exitCode != 0) = false := by simp [hzero]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          change RequiredTheoremsOutcome target w
            ((IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout >>= _) w₃)
          cases hw : IO.FS.writeFile (realTarget / "specification-built-modules.json") out.stdout w₃ with
          | error e w₄ =>
            rw [io_bind_error hw]
            exact .writeError realTarget out e w₁ w₂ w₃ w₄ hr haq hq hzero hw
          | ok u w₄ =>
            cases u
            rw [io_bind_ok hw]
            cases hac : announceRequiredCheck w₄ with
            | error e w₅ =>
              rw [io_bind_error hac]
              exact .announceCheckError realTarget out e w₁ w₂ w₃ w₄ w₅ hr haq hq hzero hw hac
            | ok u w₅ =>
              cases u
              rw [io_bind_ok hac]
              unfold runRequiredCheckStep
              change RequiredTheoremsOutcome target w
                ((IO.Process.spawn (requiredCheckRequestSpec (realTarget / "specification-built-modules.json")) >>= IO.Process.Child.wait) w₅)
              cases hsp : IO.Process.spawn (requiredCheckRequestSpec (realTarget / "specification-built-modules.json")) w₅ with
              | error e w₆ =>
                rw [io_bind_error hsp]
                exact .spawnError realTarget out e w₁ w₂ w₃ w₄ w₅ w₆ hr haq hq hzero hw hac hsp
              | ok child w₆ =>
                rw [io_bind_ok hsp]
                cases hwt : child.wait w₆ with
                | error e w₇ =>
                  exact .waitError realTarget out child e w₁ w₂ w₃ w₄ w₅ w₆ w₇ hr haq hq hzero hw hac hsp hwt
                | ok code w₇ =>
                  exact .ran code w₇
                    ⟨realTarget, out, w₁, w₂, w₃, w₄, w₅, hr, haq, hq, hzero, hw, hac, ⟨w₆, child, hsp, hwt⟩⟩
        · have hne : (out.exitCode != 0) = true := by simp [hzero]
          simp only [hne, ↓reduceIte]
          exact .queryFailed realTarget out _ w₁ w₂ w₃ hr haq hq hzero

theorem runRequiredTheorems_ok (target : String) (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runRequiredTheorems target w = .ok code w') :
    RequiredTheoremsRan target code w w' := by
  have ho := runRequiredTheorems_outcome target w
  rw [h] at ho
  cases ho with
  | ran _ _ hreq => exact hreq

theorem runRequiredTheorems_zero (target : String) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runRequiredTheorems target w = .ok 0 w') :
    RequiredTheoremsRan target 0 w w' :=
  runRequiredTheorems_ok target 0 w w' h

def rootModulesTargetsSpec : List String :=
  ["@/RegulaChecker:modules", "@/RegulaContract:modules", "@/Regula:modules"]

def rootModulesQueryRequestSpec : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["query", "--json", "@/RegulaChecker:modules", "@/RegulaContract:modules", "@/Regula:modules"]
  cwd := some (System.FilePath.mk ".")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", none), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", none)]

def specLeanPathRequestSpec : IO.Process.SpawnArgs where
  cmd := "lake"
  args := #["env", "printenv", "LEAN_PATH"]
  cwd := some (System.FilePath.mk "specification")
  stdin := .null
  env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none), ("LAKE_ARTIFACT_CACHE", some "false"),
    ("REGULA_FULL", none), ("REGULA_PROOF", none), ("REGULA_SHARD", none),
    ("REGULA_RECEIPT_OUT", none), ("REGULA_BUILT_MODULES", none)]

theorem rootModulesTargets_eq : rootModulesTargets = rootModulesTargetsSpec := by rfl

theorem rootModulesQueryRequest_eq : rootModulesQueryRequest = rootModulesQueryRequestSpec := by rfl

theorem specLeanPathRequest_eq : specLeanPathRequest = specLeanPathRequestSpec := by rfl

theorem unusedImportBarrelRoots_eq : unusedImportBarrelRoots = [`RegulaSpecification] := by rfl

theorem unusedImportAllowlist_nodup : unusedImportAllowlist.Nodup := by decide +kernel

theorem unusedImportAllowlist_disjoint_barrels :
    ∀ a ∈ unusedImportAllowlist, a.module ∉ unusedImportBarrelRoots := by decide +kernel

theorem hasDupName_eq_false_iff (xs : List Lean.Name) :
    hasDupName xs = false ↔ xs.Nodup := by
  induction xs with
  | nil => simp [hasDupName]
  | cons x rest ih =>
    simp only [hasDupName, Bool.or_eq_false_iff, List.nodup_cons, ih]
    have hmem : rest.contains x = false ↔ x ∉ rest := by
      rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    rw [hmem]

theorem parseModuleJsonLines_ok (expectedCount : Nat) (stdout : String) (mods : List Lean.Name)
    (h : parseModuleJsonLines expectedCount stdout = .ok mods) :
    (nonEmptyLines stdout).length = expectedCount ∧ mods ≠ [] ∧ mods.Nodup := by
  unfold parseModuleJsonLines at h
  dsimp only at h
  by_cases hlen : (nonEmptyLines stdout).length = expectedCount
  · have hne : ((nonEmptyLines stdout).length != expectedCount) = false := by simp [hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    cases haux : parseModuleJsonLinesAux (nonEmptyLines stdout) with
    | error e =>
      simp only [haux, bind, Except.bind] at h
      cases h
    | ok ms =>
      simp only [haux, bind, Except.bind] at h
      cases hemp : ms.isEmpty with
      | true =>
        simp only [hemp, ↓reduceIte] at h
        cases h
      | false =>
        simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        cases hdup : hasDupName ms with
        | true =>
          simp only [hdup, ↓reduceIte] at h
          cases h
        | false =>
          simp only [hdup, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hne_nil : ms ≠ [] := by
            intro hn
            subst hn
            cases hemp
          have hnd : ms.Nodup := (hasDupName_eq_false_iff ms).mp hdup
          exact ⟨hlen, hne_nil, hnd⟩
  · have hne : ((nonEmptyLines stdout).length != expectedCount) = true := by simp [hlen]
    simp only [hne, ↓reduceIte] at h
    cases h

theorem samePath_comm (a b : System.FilePath) : samePath a b = samePath b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [samePath, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

theorem checkSourceCoverage_ok_iff (expected actual : List System.FilePath) :
    (checkSourceCoverage expected actual).isOk = true ↔
      (∀ e ∈ expected, ∃ a ∈ actual, samePath e a = true) ∧
      (∀ a ∈ actual, ∃ e ∈ expected, samePath e a = true) := by
  simp only [SourceCoverage.isOk, checkSourceCoverage, Bool.and_eq_true, List.isEmpty_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨fun e he' => ?_, fun a ha' => ?_⟩
    · have hne : actual.any (samePath e) ≠ false := hm e he'
      exact List.any_eq_true.mp (by cases h : actual.any (samePath e) <;> simp_all)
    · have hne : expected.any (samePath a) ≠ false := he a ha'
      obtain ⟨e, he'', hsp⟩ := List.any_eq_true.mp (by cases h : expected.any (samePath a) <;> simp_all)
      exact ⟨e, he'', by rw [samePath_comm]; exact hsp⟩
  · rintro ⟨hm, he⟩
    refine ⟨fun e he' hf => ?_, fun a ha' hf => ?_⟩
    · have ht : actual.any (samePath e) = true := List.any_eq_true.mpr (hm e he')
      rw [ht] at hf; cases hf
    · obtain ⟨e, he'', hsp⟩ := he a ha'
      have ht : expected.any (samePath a) = true :=
        List.any_eq_true.mpr ⟨e, he'', by rw [samePath_comm]; exact hsp⟩
      rw [ht] at hf; cases hf

theorem importSubsumes_refl (a : Lean.Import) : importSubsumes a a = true := by
  simp [importSubsumes]

theorem importSubsumes_trans {a b c : Lean.Import}
    (hab : importSubsumes a b = true) (hbc : importSubsumes b c = true) :
    importSubsumes a c = true := by
  unfold importSubsumes at hab hbc ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hab hbc ⊢
  refine ⟨⟨⟨hab.1.1.1.trans hbc.1.1.1, hab.1.1.2.trans hbc.1.1.2⟩, ?_⟩, ?_⟩
  · rcases hbc.1.2 with hc | hb
    · exact .inl hc
    · rcases hab.1.2 with hb' | ha
      · rw [hb] at hb'; cases hb'
      · exact .inr ha
  · rcases hbc.2 with hc | hb
    · exact .inl hc
    · rcases hab.2 with hb' | ha
      · rw [hb] at hb'; cases hb'
      · exact .inr ha

theorem findDuplicateImportsAux_eq_nil_iff (prev rest : List Lean.Import) :
    findDuplicateImportsAux prev rest = [] ↔
      (∀ b ∈ rest, ∀ a ∈ prev, importSubsumes a b = false) ∧
      (∀ i j, (hi : i < rest.length) → (hj : j < rest.length) → i ≠ j →
        importSubsumes rest[i] rest[j] = false) := by
  induction rest generalizing prev with
  | nil =>
    simp [findDuplicateImportsAux]
  | cons imp tail ih =>
    unfold findDuplicateImportsAux
    by_cases hsub : importIsSubsumedBy imp prev tail = true
    · simp only [hsub, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨hprev, hpair⟩
      unfold importIsSubsumedBy at hsub
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsub
      rcases hsub with ⟨a, ha, hs⟩ | ⟨a, ha, hs, _⟩
      · have hf := hprev imp List.mem_cons_self a ha
        rw [hs] at hf
        cases hf
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        have hf := hpair (k + 1) 0 (Nat.succ_lt_succ hk) (Nat.zero_lt_succ _) (Nat.succ_ne_zero k)
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hf
        rw [hs] at hf
        cases hf
    · simp only [hsub, Bool.false_eq_true, ↓reduceIte, ih]
      have hsubF : importIsSubsumedBy imp prev tail = false := Bool.eq_false_iff.mpr hsub
      unfold importIsSubsumedBy at hsubF
      simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at hsubF
      obtain ⟨hprevImp, htailImp⟩ := hsubF
      constructor
      · rintro ⟨hrestPrev, hrestPair⟩
        refine ⟨fun b hb a ha => ?_, fun i j hi hj hne => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact Bool.eq_false_iff.mpr (hprevImp a ha)
          · exact hrestPrev b hb' a (List.mem_cons_of_mem imp ha)
        · cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hne
            | succ j' =>
              have hj' : j' < tail.length := Nat.lt_of_succ_lt_succ hj
              exact hrestPrev tail[j'] (List.getElem_mem hj') imp List.mem_cons_self
          | succ i' =>
            cases j with
            | zero =>
              have hi' : i' < tail.length := Nat.lt_of_succ_lt_succ hi
              have hnot := htailImp tail[i'] (List.getElem_mem hi')
              have himpTail : importSubsumes imp tail[i'] = false :=
                hrestPrev tail[i'] (List.getElem_mem hi') imp List.mem_cons_self
              cases hti : importSubsumes tail[i'] imp with
              | false => exact hti
              | true => exact absurd ⟨hti, himpTail⟩ hnot
            | succ j' =>
              exact hrestPair i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                (fun heq => hne (congrArg Nat.succ heq))
      · rintro ⟨hprevAll, hpairAll⟩
        refine ⟨fun b hb a ha => ?_, fun i j hi hj hne => ?_⟩
        · rcases List.mem_cons.mp ha with rfl | ha'
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
            have hf := hpairAll 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk) (Nat.zero_ne_add_one k)
            simpa using hf
          · exact hprevAll b (List.mem_cons_of_mem imp hb) a ha'
        · exact hpairAll (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
            (fun heq => hne (Nat.succ.inj heq))

theorem findDuplicateImports_eq_nil_iff (imps : List Lean.Import) :
    findDuplicateImports imps = [] ↔
      ∀ i j, (hi : i < imps.length) → (hj : j < imps.length) → i ≠ j →
        importSubsumes imps[i] imps[j] = false := by
  simp [findDuplicateImports, findDuplicateImportsAux_eq_nil_iff]

theorem nat_xor_and_eq_zero_iff (r a : Nat) :
    (r ^^^ (r &&& a)) = 0 ↔ ∀ i : Nat, r.testBit i = true → a.testBit i = true := by
  constructor
  · intro h i hri
    have ht := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit, hri, Bool.true_and] at ht
    cases ha : a.testBit i with
    | true => rfl
    | false => rw [ha] at ht; cases ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases hr : r.testBit i with
    | false => rfl
    | true => simp [h i hr]

theorem Needs.get_unionAll (a b : Needs) (k : NeedsKind) :
    (a.unionAll b).get k = (a.get k).union (b.get k) := by
  cases k with
  | mk e m => cases e <;> cases m <;> rfl

theorem Needs.coversKind_iff (avail req : Needs) (k : NeedsKind) :
    Needs.coversKind avail req k = true ↔
      ∀ i : Nat, (req.get k).toNat.testBit i = true →
        (avail.get k).toNat.testBit i = true ∨
        (k.isExported = false ∧ (avail.get { k with isExported := true }).toNat.testBit i = true) := by
  unfold Needs.coversKind
  simp only [beq_iff_eq, nat_xor_and_eq_zero_iff]
  cases hk : k.isExported with
  | true =>
    simp
  | false =>
    simp [Bitset.union, Nat.testBit_or, Bool.or_eq_true]

theorem Needs.covers_iff (avail req : Needs) :
    avail.covers req = true ↔
      ∀ k ∈ NeedsKind.all, ∀ i : Nat, (req.get k).toNat.testBit i = true →
        (avail.get k).toNat.testBit i = true ∨
        (k.isExported = false ∧ (avail.get { k with isExported := true }).toNat.testBit i = true) := by
  simp [Needs.covers, Needs.coversKind_iff]

theorem Bitset.union_comm (a b : Bitset) : a.union b = b.union a := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      simp only [Bitset.union, Bitset.mk.injEq]
      apply Nat.eq_of_testBit_eq
      intro i
      simp [Nat.testBit_or, Bool.or_comm]

theorem Bitset.union_assoc (a b c : Bitset) : (a.union b).union c = a.union (b.union c) := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      cases c with
      | mk z =>
        simp only [Bitset.union, Bitset.mk.injEq]
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_or, Bool.or_assoc]

theorem Bitset.empty_union (a : Bitset) : Bitset.empty.union a = a := by
  cases a
  simp [Bitset.empty, Bitset.union]

theorem Needs.unionAll_comm (a b : Needs) : a.unionAll b = b.unionAll a := by
  cases a; cases b
  simp [Needs.unionAll, Bitset.union_comm]

theorem Needs.unionAll_assoc (a b c : Needs) : (a.unionAll b).unionAll c = a.unionAll (b.unionAll c) := by
  cases a; cases b; cases c
  simp [Needs.unionAll, Bitset.union_assoc]

theorem Needs.empty_unionAll (a : Needs) : ({} : Needs).unionAll a = a := by
  cases a
  simp [Needs.unionAll, Bitset.empty_union]

theorem unionContribs_foldl (init : Needs) (xs : List (Lean.Import × Needs)) :
    xs.foldl (fun acc p => acc.unionAll p.2) init = init.unionAll (unionContribs xs) := by
  induction xs generalizing init with
  | nil =>
    show init = init.unionAll {}
    rw [Needs.unionAll_comm init {}, Needs.empty_unionAll]
  | cons x rest ih =>
    unfold unionContribs
    simp only [List.foldl_cons]
    rw [ih, ih, Needs.empty_unionAll, Needs.unionAll_assoc]

theorem unionContribs_cons (x : Lean.Import × Needs) (rest : List (Lean.Import × Needs)) :
    unionContribs (x :: rest) = x.2.unionAll (unionContribs rest) := by
  unfold unionContribs
  simp only [List.foldl_cons, Needs.empty_unionAll]
  exact unionContribs_foldl x.2 rest

theorem greedyRedundantSplit_sound (base needs : Needs)
    (keptRev rest : List (Lean.Import × Needs))
    (hcov : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)).covers needs = true) :
    (base.unionAll (unionContribs (greedyRedundantSplit base needs keptRev rest).2)).covers needs = true := by
  induction rest generalizing keptRev with
  | nil =>
    simpa [greedyRedundantSplit, unionContribs, Needs.unionAll_comm, Needs.empty_unionAll] using hcov
  | cons p tl ih =>
    rcases p with ⟨imp, c⟩
    unfold greedyRedundantSplit
    dsimp only
    by_cases hcan : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs tl)).covers needs = true
    · simp only [hcan, ↓reduceIte]
      exact ih keptRev hcan
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
      apply ih ((imp, c) :: keptRev)
      have heq :
          (base.unionAll (unionContribs ((imp, c) :: keptRev))).unionAll (unionContribs tl) =
          (base.unionAll (unionContribs keptRev)).unionAll (unionContribs ((imp, c) :: tl)) := by
        rw [unionContribs_cons, unionContribs_cons]
        rw [Needs.unionAll_comm c (unionContribs keptRev)]
        rw [← Needs.unionAll_assoc base (unionContribs keptRev) c]
        rw [Needs.unionAll_assoc (base.unionAll (unionContribs keptRev)) c (unionContribs tl)]
      rw [heq]
      exact hcov

theorem greedyRedundant_sound (base needs : Needs) (cands : List (Lean.Import × Needs))
    (hcov : (base.unionAll (unionContribs cands)).covers needs = true) :
    (base.unionAll (unionContribs (greedyRedundantSplit base needs [] cands).2)).covers needs = true := by
  apply greedyRedundantSplit_sound base needs [] cands
  have hnil : unionContribs [] = {} := rfl
  rw [hnil, Needs.unionAll_comm base {}, Needs.empty_unionAll]
  exact hcov

theorem judgeUnusedImports_ok_iff (barrels : List Lean.Name) (allowlist : List AllowedUnusedImport)
    (observed : List (Lean.Name × Lean.Import)) :
    (judgeUnusedImports barrels allowlist observed).isOk = true ↔
      (∀ p ∈ observed,
        (∃ b ∈ barrels, matchesBarrelRoot b p.1 p.2 = true) ∨
        (∃ a ∈ allowlist, a.matchesImport p.1 p.2 = true)) ∧
      (∀ a ∈ allowlist, ∃ p ∈ observed, a.matchesImport p.1 p.2 = true) ∧
      (∀ b ∈ barrels, ∃ p ∈ observed, matchesBarrelRoot b p.1 p.2 = true) := by
  simp only [UnusedImportVerdict.isOk, judgeUnusedImports, Bool.and_eq_true, List.isEmpty_iff,
    List.filter_eq_nil_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hu, hsa⟩, hsb⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_, fun b hb => ?_⟩
    · have h := hu p hp
      cases hb : barrels.any (fun b => matchesBarrelRoot b p.1 p.2) with
      | true => exact .inl (List.any_eq_true.mp hb)
      | false =>
        cases ha : allowlist.any (fun a => a.matchesImport p.1 p.2) with
        | true => exact .inr (List.any_eq_true.mp ha)
        | false => simp [hb, ha] at h
    · have h := hsa a ha
      cases ho : observed.any (fun p => a.matchesImport p.1 p.2) with
      | true => exact List.any_eq_true.mp ho
      | false => exact absurd ho h
    · have h := hsb b hb
      cases ho : observed.any (fun p => matchesBarrelRoot b p.1 p.2) with
      | true => exact List.any_eq_true.mp ho
      | false => exact absurd ho h
  · rintro ⟨hu, hsa, hsb⟩
    refine ⟨⟨fun p hp hboth => ?_, fun a ha hf => ?_⟩, fun b hb hf => ?_⟩
    · rcases hu p hp with ⟨b, hb, hm⟩ | ⟨a, ha, hm⟩
      · have ht : (barrels.any fun b => matchesBarrelRoot b p.1 p.2) = true := List.any_eq_true.mpr ⟨b, hb, hm⟩
        simp [ht] at hboth
      · have ht : (allowlist.any fun a => a.matchesImport p.1 p.2) = true := List.any_eq_true.mpr ⟨a, ha, hm⟩
        simp [ht] at hboth
    · have ht : (observed.any fun p => a.matchesImport p.1 p.2) = true := List.any_eq_true.mpr (hsa a ha)
      rw [ht] at hf; cases hf
    · have ht : (observed.any fun p => matchesBarrelRoot b p.1 p.2) = true := List.any_eq_true.mpr (hsb b hb)
      rw [ht] at hf; cases hf

theorem list_mem_of_nodup_subset_length {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length = l₂.length →
      ∀ y ∈ l₂, y ∈ l₁
  | [], l₂, _, _, hlen => by
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hlen
  | a :: rest, l₂, hnd, hsub, hlen => by
    intro y hy
    by_cases hya : y = a
    · exact hya ▸ List.mem_cons_self
    · rw [List.nodup_cons] at hnd
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hlen' : rest.length = (l₂.erase a).length := by
        have her := List.length_erase_of_mem ha
        simp only [List.length_cons] at hlen
        omega
      have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have hy' : y ∈ l₂.erase a := (List.mem_erase_of_ne hya).mpr hy
      exact List.mem_cons_of_mem a
        (list_mem_of_nodup_subset_length rest (l₂.erase a) hnd.2 hsub' hlen' y hy')

theorem hashSet_covers_of_subset_size (checked : Std.HashSet Lean.Name) (targets : List Lean.Name)
    (hsub : ∀ m, checked.contains m = true → m ∈ targets)
    (hsz : checked.size = targets.length) :
    ∀ m ∈ targets, checked.contains m = true := by
  have hnd : checked.toList.Nodup :=
    checked.distinct_toList.imp (fun h heq => by subst heq; simp at h)
  have hsubL : ∀ x ∈ checked.toList, x ∈ targets := fun x hx =>
    hsub x (Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hx))
  have hlen : checked.toList.length = targets.length := by
    rw [Std.HashSet.length_toList, hsz]
  intro m hm
  have hml := list_mem_of_nodup_subset_length checked.toList targets hnd hsubL hlen m hm
  exact Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hml)

theorem foldl_insert_contains (xs : List Lean.Name) (init : Std.HashSet Lean.Name) (m : Lean.Name) :
    (xs.foldl (init := init) fun s x => s.insert x).contains m = true ↔
      init.contains m = true ∨ m ∈ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons]
    constructor
    · rintro ((rfl | hi) | hr)
      · exact .inr (.inl rfl)
      · exact .inl hi
      · exact .inr (.inr hr)
    · rintro (hi | rfl | hr)
      · exact .inl (.inr hi)
      · exact .inl (.inl rfl)
      · exact .inr hr

theorem addExtraModUses_ok (env : Lean.Environment) (needs out : Needs)
    (uses : List (Lean.Name × Bool × Bool))
    (h : addExtraModUses env needs uses = .ok out) :
    ∀ u ∈ uses, ∃ j, env.getModuleIdx? u.1 = some j := by
  induction uses generalizing needs with
  | nil => simp
  | cons u rest ih =>
    rcases u with ⟨mod, isExported, isMeta⟩
    intro v hv
    unfold addExtraModUses at h
    cases hidx : env.getModuleIdx? mod with
    | none =>
      simp only [hidx] at h
      cases h
    | some j =>
      simp only [hidx] at h
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨j, hidx⟩
      · exact ih _ h v hv'

theorem calcModuleNeeds_ok (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (selfTrans : Needs)
    (i : Nat) (needs : Needs)
    (h : calcModuleNeeds env reserved indirectUses selfTrans i = .ok needs) :
    (∃ modData, env.header.moduleData[i]? = some modData) ∧
    ∀ use ∈ (Lean.getExtraModUses env i).toList, ∃ j, env.getModuleIdx? use.module = some j := by
  unfold calcModuleNeeds at h
  cases hmd : env.header.moduleData[i]? with
  | none =>
    simp only [hmd] at h
    cases h
  | some modData =>
    simp only [hmd] at h
    refine ⟨⟨modData, rfl⟩, fun use huse => ?_⟩
    exact addExtraModUses_ok env _ needs _ h (use.module, use.isExported, use.isMeta)
      (List.mem_map_of_mem (f := fun u => (u.module, u.isExported, u.isMeta)) huse)

theorem collectModuleTransDeps_ok (env : Lean.Environment) (transDeps : Array Needs)
    (init out : Needs) (imps : List Lean.Import)
    (h : collectModuleTransDeps env transDeps init imps = .ok out) :
    ∀ imp ∈ imps, ∃ j depTrans,
      env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
  induction imps generalizing init with
  | nil => simp
  | cons imp rest ih =>
    intro x hx
    unfold collectModuleTransDeps at h
    cases hidx : env.getModuleIdx? imp.module with
    | none =>
      simp only [hidx] at h
      cases h
    | some j =>
      simp only [hidx] at h
      cases htd : transDeps[j.toNat]? with
      | none =>
        simp only [htd] at h
        cases h
      | some depTrans =>
        simp only [htd] at h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨j, depTrans, hidx, htd⟩
        · exact ih _ h x hx'

theorem collectTransDepsAux_ok (env : Lean.Environment)
    (indirectUses indirectUses' : Std.HashMap Lean.Name (Array Lean.ModuleIdx))
    (transDeps transDeps' : Array Needs) (revPreserve revPreserve' : Bitset)
    (idxs : List Nat)
    (h : collectTransDepsAux env indirectUses transDeps revPreserve idxs =
      .ok (indirectUses', transDeps', revPreserve')) :
    transDeps'.size = transDeps.size + idxs.length ∧
    ∀ i ∈ idxs, ∃ mod, env.header.moduleData[i]? = some mod ∧
      ∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j := by
  induction idxs generalizing indirectUses transDeps revPreserve with
  | nil =>
    unfold collectTransDepsAux at h
    obtain ⟨_, rfl, _⟩ := Except.ok.inj h
    simp
  | cons i rest ih =>
    unfold collectTransDepsAux at h
    dsimp only at h
    cases hmd : env.header.moduleData[i]? with
    | none =>
      simp only [hmd] at h
      cases h
    | some mod =>
      simp only [hmd] at h
      cases ht : collectModuleTransDeps env transDeps {} mod.imports.toList with
      | error e =>
        simp only [ht, bind, Except.bind] at h
        cases h
      | ok t =>
        simp only [ht, bind, Except.bind] at h
        obtain ⟨hsz, hrest⟩ := ih _ (transDeps.push t) _ h
        refine ⟨by rw [hsz, Array.size_push, List.length_cons]; omega, fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk'
        · refine ⟨mod, hmd, fun imp himp => ?_⟩
          obtain ⟨j, _, hj, _⟩ := collectModuleTransDeps_ok env transDeps {} t mod.imports.toList ht imp himp
          exact ⟨j, hj⟩
        · exact hrest k hk'

theorem collectTransDeps_ok (env : Lean.Environment)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx))
    (transDeps : Array Needs) (revPreserve : Bitset)
    (h : collectTransDeps env = .ok (indirectUses, transDeps, revPreserve)) :
    transDeps.size = env.header.moduleData.size ∧
    ∀ i < env.header.moduleData.size, ∃ mod, env.header.moduleData[i]? = some mod ∧
      ∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j := by
  obtain ⟨hsz, hall⟩ := collectTransDepsAux_ok env {} indirectUses #[] transDeps Bitset.empty revPreserve
    (List.range env.header.moduleData.size) h
  refine ⟨by simpa using hsz, fun i hi => hall i (List.mem_range.mpr hi)⟩

theorem collectImportCandidates_ok (env : Lean.Environment) (transDeps : Array Needs)
    (imps : List Lean.Import) (baseAvail : Needs) (cands : List (Nat × Lean.Import × Needs))
    (h : collectImportCandidates env transDeps imps = .ok (baseAvail, cands)) :
    ∀ imp ∈ imps, ∃ j depTrans,
      env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
  induction imps generalizing baseAvail cands with
  | nil => simp
  | cons imp rest ih =>
    intro x hx
    unfold collectImportCandidates at h
    cases hidx : env.getModuleIdx? imp.module with
    | none =>
      simp only [hidx] at h
      cases h
    | some j =>
      simp only [hidx] at h
      cases htd : transDeps[j.toNat]? with
      | none =>
        simp only [htd] at h
        cases h
      | some depTrans =>
        simp only [htd] at h
        cases hrest : collectImportCandidates env transDeps rest with
        | error e =>
          simp only [hrest, bind, Except.bind] at h
          cases h
        | ok pair =>
          rcases pair with ⟨b, cs⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨j, depTrans, hidx, htd⟩
          · exact ih b cs hrest x hx'

def ModuleAnalysisSound (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Bitset) (i : Nat) (modName : Lean.Name)
    (observed : List (Lean.Name × Lean.Import)) : Prop :=
  ∃ (modData : Lean.ModuleData) (selfTrans rawNeeds baseAvail : Needs)
    (cands : List (Nat × Lean.Import × Needs)),
    env.header.moduleNames[i]? = some modName ∧
    env.header.moduleData[i]? = some modData ∧
    transDeps[i]? = some selfTrans ∧
    calcModuleNeeds env reserved indirectUses selfTrans i = .ok rawNeeds ∧
    (∀ use ∈ (Lean.getExtraModUses env i).toList, ∃ j, env.getModuleIdx? use.module = some j) ∧
    collectImportCandidates env transDeps modData.imports.toList = .ok (baseAvail, cands) ∧
    (∀ imp ∈ modData.imports.toList, ∃ j depTrans,
      env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans) ∧
    let needs := addRevPreserveNeeds selfTrans revPreserve env.header.moduleData.size rawNeeds
    let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
    (baseAvail.unionAll (unionContribs sortedCands)).covers needs = true ∧
    (baseAvail.unionAll (unionContribs (greedyRedundantSplit baseAvail needs [] sortedCands).2)).covers needs = true ∧
    ∀ imp ∈ greedyRedundant baseAvail needs sortedCands, (modName, imp) ∈ observed

theorem ModuleAnalysisSound.mono {env : Lean.Environment} {reserved : Std.HashSet Lean.Name}
    {indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)} {transDeps : Array Needs}
    {revPreserve : Bitset} {i : Nat} {modName : Lean.Name}
    {obs₁ obs₂ : List (Lean.Name × Lean.Import)}
    (hsub : ∀ p ∈ obs₁, p ∈ obs₂)
    (h : ModuleAnalysisSound env reserved indirectUses transDeps revPreserve i modName obs₁) :
    ModuleAnalysisSound env reserved indirectUses transDeps revPreserve i modName obs₂ := by
  rcases h with ⟨modData, selfTrans, rawNeeds, baseAvail, cands, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨modData, selfTrans, rawNeeds, baseAvail, cands, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun imp himp => hsub _ (h10 imp himp)⟩

theorem checkEnvModules_ok (env : Lean.Environment) (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Bitset) (targetSet checked checked' : Std.HashSet Lean.Name)
    (observed observed' : List (Lean.Name × Lean.Import)) (idxs : List Nat)
    (h : checkEnvModules env reserved indirectUses transDeps revPreserve targetSet checked observed idxs =
      .ok (checked', observed')) :
    (∀ m, checked.contains m = true → checked'.contains m = true) ∧
    (∀ m, checked'.contains m = true → checked.contains m = true ∨ targetSet.contains m = true) ∧
    (∀ p ∈ observed, p ∈ observed') ∧
    (∀ m, checked'.contains m = true → checked.contains m = false →
      ∃ i ∈ idxs, ModuleAnalysisSound env reserved indirectUses transDeps revPreserve i m observed') := by
  induction idxs generalizing checked observed with
  | nil =>
    unfold checkEnvModules at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    refine ⟨fun _ hm => hm, fun _ hm => .inl hm, fun _ hp => hp, fun m ht hf => ?_⟩
    rw [ht] at hf
    cases hf
  | cons i rest ih =>
    unfold checkEnvModules at h
    cases hmn : env.header.moduleNames[i]? with
    | none =>
      simp only [hmn] at h
      cases h
    | some modName =>
      cases hmd : env.header.moduleData[i]? with
      | none =>
        simp only [hmn, hmd] at h
        cases h
      | some modData =>
        cases htd : transDeps[i]? with
        | none =>
          simp only [hmn, hmd, htd] at h
          cases h
        | some selfTrans =>
          simp only [hmn, hmd, htd] at h
          cases hskip : (!targetSet.contains modName || checked.contains modName) with
          | true =>
            simp only [hskip, ↓reduceIte] at h
            obtain ⟨hmono, hsub, hobs, hnew⟩ := ih checked observed h
            refine ⟨hmono, hsub, hobs, fun m ht hf => ?_⟩
            obtain ⟨k, hk, hsound⟩ := hnew m ht hf
            exact ⟨k, List.mem_cons_of_mem i hk, hsound⟩
          | false =>
            simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
            have htarget : targetSet.contains modName = true := by
              cases ht : targetSet.contains modName <;> simp [ht] at hskip
              rfl
            cases hcn : calcModuleNeeds env reserved indirectUses selfTrans i with
            | error e =>
              simp only [hcn, bind, Except.bind] at h
              cases h
            | ok rawNeeds =>
              simp only [hcn, bind, Except.bind] at h
              cases hci : collectImportCandidates env transDeps modData.imports.toList with
              | error e =>
                simp only [hci] at h
                cases h
              | ok candPair =>
                rcases candPair with ⟨baseAvail, cands⟩
                simp only [hci] at h
                cases hcov : (baseAvail.unionAll (unionContribs ((cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)))).covers
                    (addRevPreserveNeeds selfTrans revPreserve env.header.moduleData.size rawNeeds) with
                | false =>
                  simp only [hcov, Bool.not_false, ↓reduceIte] at h
                  cases h
                | true =>
                  simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hmono, hsub, hobs, hnew⟩ := ih (checked.insert modName)
                    (observed ++ (greedyRedundant baseAvail
                      (addRevPreserveNeeds selfTrans revPreserve env.header.moduleData.size rawNeeds)
                      ((cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2))).map fun imp => (modName, imp)) h
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro m hm
                    exact hmono m (by simp [Std.HashSet.contains_insert, hm])
                  · intro m hm
                    rcases hsub m hm with hins | ht
                    · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hins
                      rcases hins with rfl | hc
                      · exact .inr htarget
                      · exact .inl hc
                    · exact .inr ht
                  · intro p hp
                    exact hobs p (List.mem_append_left _ hp)
                  · intro m ht hf
                    by_cases hmeq : m = modName
                    · subst hmeq
                      refine ⟨i, List.mem_cons_self, modData, selfTrans, rawNeeds, baseAvail, cands,
                        hmn, hmd, htd, hcn, (calcModuleNeeds_ok env reserved indirectUses selfTrans i rawNeeds hcn).2,
                        hci, collectImportCandidates_ok env transDeps modData.imports.toList baseAvail cands hci,
                        hcov, greedyRedundant_sound baseAvail _ _ hcov, fun imp himp => ?_⟩
                      exact hobs _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun imp => (m, imp)) himp))
                    · have hcf : (checked.insert modName).contains m = false := by
                        simp [Std.HashSet.contains_insert, beq_false_of_ne (Ne.symm hmeq), hf]
                      obtain ⟨k, hk, hsound⟩ := hnew m ht hcf
                      exact ⟨k, List.mem_cons_of_mem i hk, hsound⟩

def ModuleCheckedInEnv (roots : List Lean.Name) (m : Lean.Name)
    (observed : List (Lean.Name × Lean.Import)) : Prop :=
  ∃ (root : Lean.Name) (s : Lean.ImportState) (env : Lean.Environment)
    (reserved : Std.HashSet Lean.Name)
    (indirectUses : Std.HashMap Lean.Name (Array Lean.ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Bitset) (i : Nat) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld),
    root ∈ roots ∧
    ((Lean.importModulesCore #[{ module := root }] (isExported := true)).run : IO (Unit × Lean.ImportState)) w₁ = .ok ((), s) w₂ ∧
    (Lean.finalizeImport s.markAllExported (isModule := true) #[{ module := root }] {}
      (leakEnv := false) (loadExts := false) : IO Lean.Environment) w₂ = .ok env w₃ ∧
    reserved = env.constants.fold (init := {}) (fun acc c _ => if Lean.isReservedName env c then acc.insert c else acc) ∧
    collectTransDeps env = .ok (indirectUses, transDeps, revPreserve) ∧
    transDeps.size = env.header.moduleData.size ∧
    (∀ k < env.header.moduleData.size, ∃ mod, env.header.moduleData[k]? = some mod ∧
      ∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j) ∧
    i < env.header.moduleData.size ∧
    ModuleAnalysisSound env reserved indirectUses transDeps revPreserve i m observed

theorem ModuleCheckedInEnv.mono {roots₁ roots₂ : List Lean.Name} {m : Lean.Name}
    {obs₁ obs₂ : List (Lean.Name × Lean.Import)}
    (hroots : ∀ r ∈ roots₁, r ∈ roots₂) (hobs : ∀ p ∈ obs₁, p ∈ obs₂)
    (h : ModuleCheckedInEnv roots₁ m obs₁) :
    ModuleCheckedInEnv roots₂ m obs₂ := by
  rcases h with ⟨root, s, env, reserved, indirectUses, transDeps, revPreserve, i, w₁, w₂, w₃,
    hr, hcore, hfin, hres, hctd, hsz, hall, hi, hsound⟩
  exact ⟨root, s, env, reserved, indirectUses, transDeps, revPreserve, i, w₁, w₂, w₃,
    hroots root hr, hcore, hfin, hres, hctd, hsz, hall, hi, hsound.mono hobs⟩

theorem checkOneRootEnv_ok (root : Lean.Name) (targetSet checked checked' : Std.HashSet Lean.Name)
    (observed observed' : List (Lean.Name × Lean.Import)) (w w' : ST.Internal.Void IO.RealWorld)
    (h : checkOneRootEnv root targetSet checked observed w = .ok (checked', observed') w') :
    (∀ m, checked.contains m = true → checked'.contains m = true) ∧
    (∀ m, checked'.contains m = true → checked.contains m = true ∨ targetSet.contains m = true) ∧
    (∀ p ∈ observed, p ∈ observed') ∧
    (∀ m, checked'.contains m = true → checked.contains m = false →
      ModuleCheckedInEnv [root] m observed') := by
  unfold checkOneRootEnv at h
  dsimp only at h
  cases hcore : ((Lean.importModulesCore #[{ module := root }] (isExported := true)).run :
      IO (Unit × Lean.ImportState)) w with
  | error _ _ =>
    rw [io_bind_error hcore] at h
    cases h
  | ok coreRes w₁ =>
    rcases coreRes with ⟨u, s⟩
    cases u
    rw [io_bind_ok hcore] at h
    dsimp only at h
    cases hfin : (Lean.finalizeImport s.markAllExported (isModule := true) #[{ module := root }] {}
        (leakEnv := false) (loadExts := false) : IO Lean.Environment) w₁ with
    | error _ _ =>
      rw [io_bind_error hfin] at h
      cases h
    | ok env w₂ =>
      rw [io_bind_ok hfin] at h
      cases htd : (IO.ofExcept (collectTransDeps env) :
          IO (Std.HashMap Lean.Name (Array Lean.ModuleIdx) × Array Needs × Bitset)) w₂ with
      | error _ _ =>
        rw [io_bind_error htd] at h
        cases h
      | ok tdRes w₃ =>
        rcases tdRes with ⟨indirectUses, transDeps, revPreserve⟩
        rw [io_bind_ok htd] at h
        dsimp only at h
        obtain ⟨hctd, rfl⟩ := io_ofExcept_ok htd
        obtain ⟨hcem, rfl⟩ := io_ofExcept_ok h
        obtain ⟨hsz, hall⟩ := collectTransDeps_ok env indirectUses transDeps revPreserve hctd
        obtain ⟨hmono, hsub, hobs, hnew⟩ := checkEnvModules_ok env _ indirectUses transDeps
          revPreserve targetSet checked checked' observed observed'
          (List.range env.header.moduleData.size) hcem
        refine ⟨hmono, hsub, hobs, fun m ht hf => ?_⟩
        obtain ⟨i, hi, hsound⟩ := hnew m ht hf
        exact ⟨root, s, env, _, indirectUses, transDeps, revPreserve, i, w, w₁, w₂,
          List.mem_cons_self, hcore, hfin, rfl, hctd, hsz, hall, List.mem_range.mp hi, hsound⟩

theorem checkEnvsForRoots_ok (targetSet checked checked' : Std.HashSet Lean.Name)
    (observed observed' : List (Lean.Name × Lean.Import))
    (roots : List Lean.Name) (w w' : ST.Internal.Void IO.RealWorld)
    (h : checkEnvsForRoots targetSet checked observed roots w = .ok (checked', observed') w') :
    (∀ m, checked.contains m = true → checked'.contains m = true) ∧
    (∀ m, checked'.contains m = true → checked.contains m = true ∨ targetSet.contains m = true) ∧
    (∀ p ∈ observed, p ∈ observed') ∧
    (∀ m, checked'.contains m = true → checked.contains m = false →
      ModuleCheckedInEnv roots m observed') := by
  induction roots generalizing checked observed w with
  | nil =>
    rw [checkEnvsForRoots] at h
    obtain ⟨hp, -⟩ := EST.Out.ok.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    refine ⟨fun _ hm => hm, fun _ hm => .inl hm, fun _ hp => hp, fun m ht hf => ?_⟩
    rw [ht] at hf
    cases hf
  | cons r rest ih =>
    rw [checkEnvsForRoots] at h
    cases hc : checked.contains r with
    | true =>
      simp only [hc, ↓reduceIte] at h
      obtain ⟨hmono, hsub, hobs, hnew⟩ := ih checked observed w h
      refine ⟨hmono, hsub, hobs, fun m ht hf => ?_⟩
      exact (hnew m ht hf).mono (fun _ hx => List.mem_cons_of_mem r hx) (fun _ hp => hp)
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : checkOneRootEnv r targetSet checked observed w with
      | error _ _ =>
        rw [io_bind_error h1] at h
        cases h
      | ok pair₁ w₁ =>
        rcases pair₁ with ⟨checked₁, observed₁⟩
        rw [io_bind_ok h1] at h
        obtain ⟨hmono1, hsub1, hobs1, hnew1⟩ :=
          checkOneRootEnv_ok r targetSet checked checked₁ observed observed₁ w w₁ h1
        obtain ⟨hmono2, hsub2, hobs2, hnew2⟩ := ih checked₁ observed₁ w₁ h
        refine ⟨fun m hm => hmono2 m (hmono1 m hm), ?_, fun p hp => hobs2 p (hobs1 p hp), ?_⟩
        · intro m hm
          rcases hsub2 m hm with h1m | ht
          · exact hsub1 m h1m
          · exact .inr ht
        · intro m ht hf
          cases hc1 : checked₁.contains m with
          | true =>
            exact (hnew1 m hc1 hf).mono
              (fun _ hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self) hobs2
          | false =>
            exact (hnew2 m ht hc1).mono (fun _ hx => List.mem_cons_of_mem r hx) (fun _ hp => hp)

theorem leanFilesOnly_io (paths : List System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (files : List System.FilePath)
    (h : leanFilesOnly paths w = .ok files w') :
    (∀ p ∈ files, p ∈ paths ∧ p.extension = some "lean" ∧
      ∃ w₁ w₂, (p.isDir : IO Bool) w₁ = .ok false w₂) ∧
    ∀ p ∈ paths, p ∈ files ∨ p.extension ≠ some "lean" ∨
      ∃ w₁ w₂, (p.isDir : IO Bool) w₁ = .ok true w₂ := by
  induction paths generalizing w w' files with
  | nil =>
    rw [leanFilesOnly] at h
    obtain ⟨rfl, -⟩ := EST.Out.ok.inj h
    simp
  | cons q rest ih =>
    rw [leanFilesOnly] at h
    cases hq : (q.isDir : IO Bool) w with
    | error _ _ =>
      rw [io_bind_error hq] at h
      cases h
    | ok d w₁ =>
      rw [io_bind_ok hq] at h
      cases hr : leanFilesOnly rest w₁ with
      | error _ _ =>
        rw [io_bind_error hr] at h
        cases h
      | ok others w₂ =>
        rw [io_bind_ok hr] at h
        obtain ⟨hf, -⟩ := EST.Out.ok.inj h
        obtain ⟨i1, i2⟩ := ih w₁ w₂ others hr
        subst hf
        cases d with
        | true =>
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · obtain ⟨a, b, c⟩ := i1 p (by simpa using hp)
            exact ⟨List.mem_cons_of_mem _ a, b, c⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr (.inr ⟨w, w₁, hq⟩)
            · rcases i2 p hp with x | x | x
              · exact .inl (by simpa using x)
              · exact .inr (.inl x)
              · exact .inr (.inr x)
        | false =>
          by_cases hext : q.extension = some "lean"
          · have hcond : (!false && (q.extension == some "lean")) = true := by simp [hext]
            simp only [hcond, ↓reduceIte]
            refine ⟨fun p hp => ?_, fun p hp => ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨List.mem_cons_self, hext, w, w₁, hq⟩
              · obtain ⟨a, b, c⟩ := i1 p hp'
                exact ⟨List.mem_cons_of_mem _ a, b, c⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact .inl List.mem_cons_self
              · rcases i2 p hp' with x | x | x
                · exact .inl (List.mem_cons_of_mem _ x)
                · exact .inr (.inl x)
                · exact .inr (.inr x)
          · have hcond : (!false && (q.extension == some "lean")) = false := by simp [hext]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun p hp => ?_, fun p hp => ?_⟩
            · obtain ⟨a, b, c⟩ := i1 p hp
              exact ⟨List.mem_cons_of_mem _ a, b, c⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact .inr (.inl hext)
              · exact i2 p hp'

def WalkedLeanSources (dir : System.FilePath) (files : List System.FilePath)
    (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ (entries : Array System.FilePath) (w₁ : ST.Internal.Void IO.RealWorld),
    System.FilePath.walkDir dir (fun p => pure (p.fileName != some ".lake")) w = .ok entries w₁ ∧
    leanFilesOnly entries.toList w₁ = .ok files w' ∧
    (∀ p ∈ files, p ∈ entries.toList ∧ p.extension = some "lean" ∧
      ∃ w₂ w₃, (p.isDir : IO Bool) w₂ = .ok false w₃) ∧
    (∀ p ∈ entries.toList, p ∈ files ∨ p.extension ≠ some "lean" ∨
      ∃ w₂ w₃, (p.isDir : IO Bool) w₂ = .ok true w₃)

theorem walkLeanSources_io (dir : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (files : List System.FilePath) (h : walkLeanSources dir w = .ok files w') :
    WalkedLeanSources dir files w w' := by
  unfold walkLeanSources at h
  cases hw : System.FilePath.walkDir dir (fun p => pure (p.fileName != some ".lake")) w with
  | error _ _ =>
    rw [io_bind_error hw] at h
    cases h
  | ok entries w₁ =>
    rw [io_bind_ok hw] at h
    obtain ⟨h1, h2⟩ := leanFilesOnly_io entries.toList w₁ w' files h
    exact ⟨entries, w₁, hw, h, h1, h2⟩

def HeaderClean (path : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ (text : String) (header : Lean.Elab.HeaderSyntax)
    (st : Lean.Parser.ModuleParserState) (messages : Lean.MessageLog) (w₁ : ST.Internal.Void IO.RealWorld),
    IO.FS.readFile path w = .ok text w₁ ∧
    Lean.Parser.parseHeader (Lean.Parser.mkInputContext text path.toString) 0 w₁ = .ok (header, st, messages) w' ∧
    messages.hasErrors = false ∧
    let imps := (Lean.Elab.headerToImports header (includeInit := false)).toList
    ∀ i j, (hi : i < imps.length) → (hj : j < imps.length) → i ≠ j →
      importSubsumes imps[i] imps[j] = false

inductive HeadersClean : List System.FilePath → ST.Internal.Void IO.RealWorld → ST.Internal.Void IO.RealWorld → Prop where
  | nil (w : ST.Internal.Void IO.RealWorld) : HeadersClean [] w w
  | cons {path : System.FilePath} {rest : List System.FilePath} {w w₁ w₂ : ST.Internal.Void IO.RealWorld} :
      HeaderClean path w w₁ → HeadersClean rest w₁ w₂ → HeadersClean (path :: rest) w w₂

theorem HeadersClean.mem {paths : List System.FilePath} {w w' : ST.Internal.Void IO.RealWorld}
    (h : HeadersClean paths w w') :
    ∀ p ∈ paths, ∃ w₁ w₂, HeaderClean p w₁ w₂ := by
  induction h with
  | nil _ => simp
  | cons hhead _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨_, _, hhead⟩
    · exact ih p hp'

theorem checkHeadersList_clean (paths : List System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (h : checkHeadersList paths w = .ok ([], []) w') :
    HeadersClean paths w w' := by
  induction paths generalizing w w' with
  | nil =>
    rw [checkHeadersList] at h
    obtain ⟨-, rfl⟩ := EST.Out.ok.inj h
    exact .nil w
  | cons path rest ih =>
    rw [checkHeadersList] at h
    cases hr : IO.FS.readFile path w with
    | error _ _ =>
      rw [io_bind_error hr] at h
      cases h
    | ok text w₁ =>
      rw [io_bind_ok hr] at h
      cases hp : Lean.Parser.parseHeader (Lean.Parser.mkInputContext text path.toString) 0 w₁ with
      | error _ _ =>
        rw [io_bind_error hp] at h
        cases h
      | ok res w₂ =>
        rcases res with ⟨header, st, messages⟩
        rw [io_bind_ok hp] at h
        dsimp only at h
        cases hrest : checkHeadersList rest w₂ with
        | error _ _ =>
          rw [io_bind_error hrest] at h
          cases h
        | ok restPair w₃ =>
          rcases restPair with ⟨restErrs, restDups⟩
          rw [io_bind_ok hrest] at h
          dsimp only at h
          cases herr : messages.hasErrors with
          | true =>
            simp only [herr, ↓reduceIte] at h
            have heq := (EST.Out.ok.inj h).1
            have hfst := (Prod.mk.inj heq).1
            cases hfst
          | false =>
            simp only [herr, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨heq, rfl⟩ := EST.Out.ok.inj h
            obtain ⟨rfl, hdups⟩ := Prod.mk.inj heq
            obtain ⟨hd1, rfl⟩ := List.append_eq_nil_iff.mp hdups
            have hfnil : findDuplicateImports (Lean.Elab.headerToImports header (includeInit := false)).toList = [] :=
              List.map_eq_nil_iff.mp hd1
            have hnodup := (findDuplicateImports_eq_nil_iff _).mp hfnil
            exact .cons ⟨text, header, st, messages, w₁, hr, hp, herr, hnodup⟩ (ih w₂ w₃ hrest)

inductive OLeansVerified : List Lean.Name → ST.Internal.Void IO.RealWorld → ST.Internal.Void IO.RealWorld → Prop where
  | nil (w : ST.Internal.Void IO.RealWorld) : OLeansVerified [] w w
  | cons {m : Lean.Name} {rest : List Lean.Name} {olean : System.FilePath} {w w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld} :
      Lean.findOLean m w = .ok olean w₁ →
      (olean.pathExists : IO Bool) w₁ = .ok true w₂ →
      OLeansVerified rest w₂ w₃ →
      OLeansVerified (m :: rest) w w₃

theorem OLeansVerified.mem {mods : List Lean.Name} {w w' : ST.Internal.Void IO.RealWorld}
    (h : OLeansVerified mods w w') :
    ∀ m ∈ mods, ∃ olean w₁ w₂ w₃,
      Lean.findOLean m w₁ = .ok olean w₂ ∧ (olean.pathExists : IO Bool) w₂ = .ok true w₃ := by
  induction h with
  | nil _ => simp
  | cons hf he _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨_, _, _, _, hf, he⟩
    · exact ih m hm'

theorem verifyOLeansExist_ok (mods : List Lean.Name) (w w' : ST.Internal.Void IO.RealWorld)
    (h : verifyOLeansExist mods w = .ok () w') :
    OLeansVerified mods w w' := by
  induction mods generalizing w with
  | nil =>
    rw [verifyOLeansExist] at h
    obtain ⟨-, rfl⟩ := EST.Out.ok.inj h
    exact .nil w
  | cons m rest ih =>
    rw [verifyOLeansExist] at h
    cases hf : Lean.findOLean m w with
    | error _ _ =>
      rw [io_bind_error hf] at h
      cases h
    | ok olean w₁ =>
      rw [io_bind_ok hf] at h
      cases he : (olean.pathExists : IO Bool) w₁ with
      | error _ _ =>
        rw [io_bind_error he] at h
        cases h
      | ok exists_ w₂ =>
        rw [io_bind_ok he] at h
        cases exists_ with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases h
        | true =>
          simp only [↓reduceIte] at h
          exact .cons hf he (ih w₂ h)

def UnusedImportsLoadedClean (rootMods specMods : List Lean.Name) (leanPath : String)
    (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  let allTargets := rootMods ++ specMods
  let expectedPaths :=
    rootMods.map (moduleSourcePath "lean") ++
    specMods.map (moduleSourcePath "specification") ++
    [System.FilePath.mk "specification" / requiredGateFile]
  allTargets.Nodup ∧
  unusedImportAllowlist.Nodup ∧
  (∀ a ∈ unusedImportAllowlist, a.module ∉ [`RegulaSpecification]) ∧
  ∃ (leanActual specActual : List System.FilePath) (sysroot : System.FilePath)
    (checked : Std.HashSet Lean.Name) (observed : List (Lean.Name × Lean.Import))
    (w₁ w₂ w₃ w₄ w₅ w₆ w₇ : ST.Internal.Void IO.RealWorld),
    WalkedLeanSources "lean" leanActual w w₁ ∧
    WalkedLeanSources "specification" specActual w₁ w₂ ∧
    (∀ e ∈ expectedPaths, ∃ a ∈ leanActual ++ specActual, samePath e a = true) ∧
    (∀ a ∈ leanActual ++ specActual, ∃ e ∈ expectedPaths, samePath e a = true) ∧
    HeadersClean expectedPaths w₂ w₃ ∧
    (Lean.findSysroot : IO System.FilePath) w₃ = .ok sysroot w₄ ∧
    (Lean.initSearchPath sysroot (System.SearchPath.parse leanPath) : IO Unit) w₄ = .ok () w₅ ∧
    OLeansVerified allTargets w₅ w₆ ∧
    checkEnvsForRoots (allTargets.foldl (init := {}) fun s m => s.insert m) {} [] allTargets.reverse w₆ =
      .ok (checked, observed) w₇ ∧
    checked.size = allTargets.length ∧
    (∀ m ∈ allTargets, checked.contains m = true ∧ ModuleCheckedInEnv allTargets m observed) ∧
    (∀ p ∈ observed,
      (∃ b ∈ [`RegulaSpecification], matchesBarrelRoot b p.1 p.2 = true) ∨
      (∃ a ∈ unusedImportAllowlist, a.matchesImport p.1 p.2 = true)) ∧
    (∀ a ∈ unusedImportAllowlist, ∃ p ∈ observed, a.matchesImport p.1 p.2 = true) ∧
    (∀ b ∈ [`RegulaSpecification], ∃ p ∈ observed, matchesBarrelRoot b p.1 p.2 = true) ∧
    IO.println s!"unused-imports check: {allTargets.length} built modules and {expectedPaths.length} source headers clean ({unusedImportAllowlist.length} allowlisted, {unusedImportBarrelRoots.length} barrel root)" w₇ = .ok () w'

theorem checkUnusedImportsLoaded_zero (rootMods specMods : List Lean.Name) (leanPath : String)
    (w w' : ST.Internal.Void IO.RealWorld)
    (h : checkUnusedImportsLoaded rootMods specMods leanPath w = .ok 0 w') :
    UnusedImportsLoadedClean rootMods specMods leanPath w w' := by
  unfold checkUnusedImportsLoaded at h
  dsimp only at h
  let allTargets := rootMods ++ specMods
  let expectedPaths :=
    rootMods.map (moduleSourcePath "lean") ++
    specMods.map (moduleSourcePath "specification") ++
    [System.FilePath.mk "specification" / requiredGateFile]
  cases hdup : hasDupName allTargets with
  | true =>
    simp only [allTargets, hdup, ↓reduceIte] at h
    cases h
  | false =>
    simp only [allTargets, hdup, Bool.false_eq_true, ↓reduceIte] at h
    have hallNodup : allTargets.Nodup := (hasDupName_eq_false_iff allTargets).mp hdup
    cases hw1 : walkLeanSources "lean" w with
    | error _ _ =>
      rw [io_bind_error hw1] at h
      cases h
    | ok leanActual w₁ =>
      rw [io_bind_ok hw1] at h
      cases hw2 : walkLeanSources "specification" w₁ with
      | error _ _ =>
        rw [io_bind_error hw2] at h
        cases h
      | ok specActual w₂ =>
        rw [io_bind_ok hw2] at h
        cases hcov : (checkSourceCoverage expectedPaths (leanActual ++ specActual)).isOk with
        | false =>
          simp only [expectedPaths, hcov, Bool.not_false, ↓reduceIte] at h
          exact False.elim (io_bind_ne_zero (fun _ _ => io_return_one_ne_zero) h)
        | true =>
          simp only [expectedPaths, hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hcovM, hcovE⟩ := (checkSourceCoverage_ok_iff expectedPaths (leanActual ++ specActual)).mp hcov
          cases hhdr : checkHeadersList expectedPaths w₂ with
          | error _ _ =>
            rw [io_bind_error hhdr] at h
            cases h
          | ok hdrPair w₃ =>
            rcases hdrPair with ⟨headerErrs, dupImports⟩
            rw [io_bind_ok hhdr] at h
            dsimp only at h
            cases hsys : (Lean.findSysroot : IO System.FilePath) w₃ with
            | error _ _ =>
              rw [io_bind_error hsys] at h
              cases h
            | ok sysroot w₄ =>
              rw [io_bind_ok hsys] at h
              cases hinit : (Lean.initSearchPath sysroot (System.SearchPath.parse leanPath) : IO Unit) w₄ with
              | error _ _ =>
                rw [io_bind_error hinit] at h
                cases h
              | ok u w₅ =>
                cases u
                rw [io_bind_ok hinit] at h
                cases hol : verifyOLeansExist allTargets w₅ with
                | error _ _ =>
                  rw [io_bind_error hol] at h
                  cases h
                | ok u w₆ =>
                  cases u
                  rw [io_bind_ok hol] at h
                  cases henv : checkEnvsForRoots
                      (allTargets.foldl (init := {}) fun s m => s.insert m) {} [] allTargets.reverse w₆ with
                  | error _ _ =>
                    rw [io_bind_error henv] at h
                    cases h
                  | ok envPair w₇ =>
                    rcases envPair with ⟨checked, observed⟩
                    rw [io_bind_ok henv] at h
                    dsimp only at h
                    by_cases hsz : checked.size = allTargets.length
                    · have hne : (checked.size != (rootMods ++ specMods).length) = false := by
                        simp [allTargets] at hsz
                        simp [hsz]
                      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
                      cases hok : (headerErrs.isEmpty && dupImports.isEmpty &&
                          (judgeUnusedImports unusedImportBarrelRoots unusedImportAllowlist observed).isOk) with
                      | false =>
                        simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
                        exact False.elim (io_bind_ne_zero (fun _ _ => io_bind_ne_zero (fun _ _ =>
                          io_bind_ne_zero (fun _ _ => io_bind_ne_zero (fun _ _ => io_return_one_ne_zero)))) h)
                      | true =>
                        simp only [hok, ↓reduceIte] at h
                        simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
                        obtain ⟨⟨rfl, rfl⟩, hver⟩ := hok
                        cases hpr : IO.println s!"unused-imports check: {allTargets.length} built modules and {expectedPaths.length} source headers clean ({unusedImportAllowlist.length} allowlisted, {unusedImportBarrelRoots.length} barrel root)" w₇ with
                        | error _ _ =>
                          rw [io_bind_error hpr] at h
                          cases h
                        | ok u w₈ =>
                          cases u
                          rw [io_bind_ok hpr] at h
                          obtain ⟨-, rfl⟩ := EST.Out.ok.inj h
                          obtain ⟨_, hsubT, _, hnewT⟩ := checkEnvsForRoots_ok
                            (allTargets.foldl (init := {}) fun s m => s.insert m) {} checked [] observed
                            allTargets.reverse w₆ w₇ henv
                          have hsubTargets : ∀ m, checked.contains m = true → m ∈ allTargets := by
                            intro m hm
                            rcases hsubT m hm with hemp | ht
                            · simp at hemp
                            · rcases (foldl_insert_contains allTargets {} m).mp ht with hemp | hmem
                              · simp at hemp
                              · exact hmem
                          have hcovTargets : ∀ m ∈ allTargets, checked.contains m = true :=
                            hashSet_covers_of_subset_size checked allTargets hsubTargets hsz
                          have hmods : ∀ m ∈ allTargets,
                              checked.contains m = true ∧ ModuleCheckedInEnv allTargets m observed := by
                            intro m hm
                            have hcm := hcovTargets m hm
                            have hmodRev := hnewT m hcm (by simp)
                            exact ⟨hcm, hmodRev.mono (fun _ hr => List.mem_reverse.mp hr) (fun _ hp => hp)⟩
                          rw [unusedImportBarrelRoots_eq] at hver
                          obtain ⟨hu, hsa, hsb⟩ :=
                            (judgeUnusedImports_ok_iff [`RegulaSpecification] unusedImportAllowlist observed).mp hver
                          have hdisj : ∀ a ∈ unusedImportAllowlist, a.module ∉ [`RegulaSpecification] := by
                            simpa [unusedImportBarrelRoots_eq] using unusedImportAllowlist_disjoint_barrels
                          exact ⟨hallNodup, unusedImportAllowlist_nodup, hdisj,
                            leanActual, specActual, sysroot, checked, observed,
                            w₁, w₂, w₃, w₄, w₅, w₆, w₇,
                            walkLeanSources_io "lean" w w₁ leanActual hw1,
                            walkLeanSources_io "specification" w₁ w₂ specActual hw2,
                            hcovM, hcovE, checkHeadersList_clean expectedPaths w₂ w₃ hhdr,
                            hsys, hinit, verifyOLeansExist_ok allTargets w₅ w₆ hol,
                            henv, hsz, hmods, hu, hsa, hsb, hpr⟩
                    · have hne : (checked.size != (rootMods ++ specMods).length) = true := by
                        simp [allTargets] at hsz
                        simp [hsz]
                      simp only [hne, ↓reduceIte] at h
                      cases h

def UnusedImportsRan (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld) : Prop :=
  ∃ (rootOut specOut leanPathOut : IO.Process.Output) (rootMods specMods : List Lean.Name)
    (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld),
    announceUnusedImports w = .ok () w₁ ∧
    (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ ∧
    rootOut.exitCode = 0 ∧
    (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ ∧
    specOut.exitCode = 0 ∧
    (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ ∧
    leanPathOut.exitCode = 0 ∧
    leanPathOut.stdout.trimAscii.toString ≠ "" ∧
    parseModuleJsonLines rootModulesTargetsSpec.length rootOut.stdout = .ok rootMods ∧
    (nonEmptyLines rootOut.stdout).length = rootModulesTargetsSpec.length ∧
    rootMods ≠ [] ∧
    rootMods.Nodup ∧
    parseModuleJsonLines 1 specOut.stdout = .ok specMods ∧
    (nonEmptyLines specOut.stdout).length = 1 ∧
    specMods ≠ [] ∧
    specMods.Nodup ∧
    checkUnusedImportsLoaded rootMods specMods leanPathOut.stdout.trimAscii.toString w₄ = .ok code w' ∧
    (code = 0 → UnusedImportsLoadedClean rootMods specMods leanPathOut.stdout.trimAscii.toString w₄ w')

inductive UnusedImportsOutcome (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld UInt32 → Prop where
  | announceError (e : IO.Error) (w₁ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .error e w₁ →
      UnusedImportsOutcome w (.error e w₁)
  | rootQueryError (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .error e w₂ →
      UnusedImportsOutcome w (.error e w₂)
  | rootQueryFailed (rootOut : IO.Process.Output) (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode ≠ 0 →
      UnusedImportsOutcome w (.error e w₂)
  | specQueryError (rootOut : IO.Process.Output) (e : IO.Error) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .error e w₃ →
      UnusedImportsOutcome w (.error e w₃)
  | specQueryFailed (rootOut specOut : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode ≠ 0 →
      UnusedImportsOutcome w (.error e w₃)
  | leanPathError (rootOut specOut : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .error e w₄ →
      UnusedImportsOutcome w (.error e w₄)
  | leanPathFailed (rootOut specOut leanPathOut : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ →
      leanPathOut.exitCode ≠ 0 →
      UnusedImportsOutcome w (.error e w₄)
  | leanPathEmpty (rootOut specOut leanPathOut : IO.Process.Output) (e : IO.Error)
      (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ →
      leanPathOut.exitCode = 0 →
      leanPathOut.stdout.trimAscii.toString = "" →
      UnusedImportsOutcome w (.error e w₄)
  | rootParseError (rootOut specOut leanPathOut : IO.Process.Output) (msg : String) (e : IO.Error)
      (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ →
      leanPathOut.exitCode = 0 →
      leanPathOut.stdout.trimAscii.toString ≠ "" →
      parseModuleJsonLines rootModulesTargetsSpec.length rootOut.stdout = .error msg →
      UnusedImportsOutcome w (.error e w₄)
  | specParseError (rootOut specOut leanPathOut : IO.Process.Output) (rootMods : List Lean.Name)
      (msg : String) (e : IO.Error) (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ →
      leanPathOut.exitCode = 0 →
      leanPathOut.stdout.trimAscii.toString ≠ "" →
      parseModuleJsonLines rootModulesTargetsSpec.length rootOut.stdout = .ok rootMods →
      parseModuleJsonLines 1 specOut.stdout = .error msg →
      UnusedImportsOutcome w (.error e w₄)
  | checkError (rootOut specOut leanPathOut : IO.Process.Output) (rootMods specMods : List Lean.Name)
      (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      announceUnusedImports w = .ok () w₁ →
      (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ = .ok rootOut w₂ →
      rootOut.exitCode = 0 →
      (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ = .ok specOut w₃ →
      specOut.exitCode = 0 →
      (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ = .ok leanPathOut w₄ →
      leanPathOut.exitCode = 0 →
      leanPathOut.stdout.trimAscii.toString ≠ "" →
      parseModuleJsonLines rootModulesTargetsSpec.length rootOut.stdout = .ok rootMods →
      parseModuleJsonLines 1 specOut.stdout = .ok specMods →
      checkUnusedImportsLoaded rootMods specMods leanPathOut.stdout.trimAscii.toString w₄ = .error e w₅ →
      UnusedImportsOutcome w (.error e w₅)
  | ran (code : UInt32) (w' : ST.Internal.Void IO.RealWorld) :
      UnusedImportsRan code w w' →
      UnusedImportsOutcome w (.ok code w')

theorem runUnusedImports_outcome (w : ST.Internal.Void IO.RealWorld) :
    UnusedImportsOutcome w (runUnusedImports w) := by
  unfold runUnusedImports
  rw [rootModulesQueryRequest_eq, requiredQueryRequest_eq, specLeanPathRequest_eq, rootModulesTargets_eq]
  cases ha : announceUnusedImports w with
  | error e w₁ =>
    rw [io_bind_error ha]
    exact .announceError e w₁ ha
  | ok u w₁ =>
    cases u
    rw [io_bind_ok ha]
    cases hr : (IO.Process.output rootModulesQueryRequestSpec : IO IO.Process.Output) w₁ with
    | error e w₂ =>
      rw [io_bind_error hr]
      exact .rootQueryError e w₁ w₂ ha hr
    | ok rootOut w₂ =>
      rw [io_bind_ok hr]
      by_cases hrZero : rootOut.exitCode = 0
      · have hrNe : (rootOut.exitCode != 0) = false := by simp [hrZero]
        simp only [hrNe, Bool.false_eq_true, ↓reduceIte]
        cases hs : (IO.Process.output requiredQueryRequestSpec : IO IO.Process.Output) w₂ with
        | error e w₃ =>
          rw [io_bind_error hs]
          exact .specQueryError rootOut e w₁ w₂ w₃ ha hr hrZero hs
        | ok specOut w₃ =>
          rw [io_bind_ok hs]
          by_cases hsZero : specOut.exitCode = 0
          · have hsNe : (specOut.exitCode != 0) = false := by simp [hsZero]
            simp only [hsNe, Bool.false_eq_true, ↓reduceIte]
            cases hl : (IO.Process.output specLeanPathRequestSpec : IO IO.Process.Output) w₃ with
            | error e w₄ =>
              rw [io_bind_error hl]
              exact .leanPathError rootOut specOut e w₁ w₂ w₃ w₄ ha hr hrZero hs hsZero hl
            | ok leanPathOut w₄ =>
              rw [io_bind_ok hl]
              by_cases hlZero : leanPathOut.exitCode = 0
              · have hlNe : (leanPathOut.exitCode != 0) = false := by simp [hlZero]
                simp only [hlNe, Bool.false_eq_true, ↓reduceIte]
                cases hEmp : leanPathOut.stdout.trimAscii.toString.isEmpty with
                | true =>
                  simp only [↓reduceIte]
                  exact .leanPathEmpty rootOut specOut leanPathOut _ w₁ w₂ w₃ w₄ ha hr hrZero hs hsZero hl hlZero
                    (String.isEmpty_iff.mp hEmp)
                | false =>
                  have hEmpty : leanPathOut.stdout.trimAscii.toString ≠ "" := fun he => by
                    have ht : leanPathOut.stdout.trimAscii.toString.isEmpty = true := String.isEmpty_iff.mpr he
                    rw [ht] at hEmp; cases hEmp
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hpr : parseModuleJsonLines rootModulesTargetsSpec.length rootOut.stdout with
                  | error msg =>
                    dsimp only
                    exact .rootParseError rootOut specOut leanPathOut msg _ w₁ w₂ w₃ w₄
                      ha hr hrZero hs hsZero hl hlZero hEmpty hpr
                  | ok rootMods =>
                    cases hps : parseModuleJsonLines 1 specOut.stdout with
                    | error msg =>
                      dsimp only
                      exact .specParseError rootOut specOut leanPathOut rootMods msg _ w₁ w₂ w₃ w₄
                        ha hr hrZero hs hsZero hl hlZero hEmpty hpr hps
                    | ok specMods =>
                      dsimp only
                      cases hchk : checkUnusedImportsLoaded rootMods specMods leanPathOut.stdout.trimAscii.toString w₄ with
                      | error e w₅ =>
                        exact .checkError rootOut specOut leanPathOut rootMods specMods e w₁ w₂ w₃ w₄ w₅
                          ha hr hrZero hs hsZero hl hlZero hEmpty hpr hps hchk
                      | ok code w₅ =>
                        obtain ⟨hrLen, hrNe, hrNodup⟩ := parseModuleJsonLines_ok _ _ _ hpr
                        obtain ⟨hsLen, hsNe, hsNodup⟩ := parseModuleJsonLines_ok _ _ _ hps
                        exact .ran code w₅
                          ⟨rootOut, specOut, leanPathOut, rootMods, specMods, w₁, w₂, w₃, w₄,
                            ha, hr, hrZero, hs, hsZero, hl, hlZero, hEmpty,
                            hpr, hrLen, hrNe, hrNodup, hps, hsLen, hsNe, hsNodup, hchk,
                            fun hzero => checkUnusedImportsLoaded_zero rootMods specMods
                              leanPathOut.stdout.trimAscii.toString w₄ w₅ (hzero ▸ hchk)⟩
              · have hlNe : (leanPathOut.exitCode != 0) = true := by simp [hlZero]
                simp only [hlNe, ↓reduceIte]
                exact .leanPathFailed rootOut specOut leanPathOut _ w₁ w₂ w₃ w₄ ha hr hrZero hs hsZero hl hlZero
          · have hsNe : (specOut.exitCode != 0) = true := by simp [hsZero]
            simp only [hsNe, ↓reduceIte]
            exact .specQueryFailed rootOut specOut _ w₁ w₂ w₃ ha hr hrZero hs hsZero
      · have hrNe : (rootOut.exitCode != 0) = true := by simp [hrZero]
        simp only [hrNe, ↓reduceIte]
        exact .rootQueryFailed rootOut _ w₁ w₂ ha hr hrZero

theorem runUnusedImports_ok (code : UInt32) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runUnusedImports w = .ok code w') :
    UnusedImportsRan code w w' := by
  have ho := runUnusedImports_outcome w
  rw [h] at ho
  cases ho with
  | ran _ _ hui => exact hui

theorem runUnusedImports_zero (w w' : ST.Internal.Void IO.RealWorld)
    (h : runUnusedImports w = .ok 0 w') :
    UnusedImportsRan 0 w w' :=
  runUnusedImports_ok 0 w w' h

inductive RunInOutcome (target root : String) (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld UInt32 → Prop where
  | lakeError (pre post : List Step) (step : Step) (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      localSteps target root = pre ++ step :: post →
      StepsAllZero pre w w₁ →
      runStep step w₁ = .error e w₂ →
      RunInOutcome target root w (.error e w₂)
  | lakeFailed (pre post : List Step) (step : Step) (code : UInt32)
      (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      localSteps target root = pre ++ step :: post →
      StepsAllZero pre w w₁ →
      StepRan step code w₁ w₂ →
      code ≠ 0 →
      sayResult (localSteps target root) (some (step, code)) w₂ = .ok () w₃ →
      RunInOutcome target root w (.ok 1 w₃)
  | lakeFailedSayError (pre post : List Step) (step : Step) (code : UInt32) (e : IO.Error)
      (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      localSteps target root = pre ++ step :: post →
      StepsAllZero pre w w₁ →
      StepRan step code w₁ w₂ →
      code ≠ 0 →
      sayResult (localSteps target root) (some (step, code)) w₂ = .error e w₃ →
      RunInOutcome target root w (.error e w₃)
  | requiredError (e : IO.Error) (w₁ w₂ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsOutcome target w₁ (.error e w₂) →
      RunInOutcome target root w (.error e w₂)
  | requiredFailed (reqCode : UInt32) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target reqCode w₁ w₂ →
      reqCode ≠ 0 →
      sayRequiredResult reqCode w₂ = .ok () w₃ →
      RunInOutcome target root w (.ok 1 w₃)
  | requiredFailedSayError (reqCode : UInt32) (e : IO.Error) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target reqCode w₁ w₂ →
      reqCode ≠ 0 →
      sayRequiredResult reqCode w₂ = .error e w₃ →
      RunInOutcome target root w (.error e w₃)
  | unusedImportsError (e : IO.Error) (w₁ w₂ w₃ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsOutcome w₂ (.error e w₃) →
      RunInOutcome target root w (.error e w₃)
  | unusedImportsFailed (uiCode : UInt32) (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsRan uiCode w₂ w₃ →
      uiCode ≠ 0 →
      sayUnusedImportsResult uiCode w₃ = .ok () w₄ →
      RunInOutcome target root w (.ok 1 w₄)
  | unusedImportsFailedSayError (uiCode : UInt32) (e : IO.Error) (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsRan uiCode w₂ w₃ →
      uiCode ≠ 0 →
      sayUnusedImportsResult uiCode w₃ = .error e w₄ →
      RunInOutcome target root w (.error e w₄)
  | noCommentsError (e : IO.Error) (w₁ w₂ w₃ w₄ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsRan 0 w₂ w₃ →
      NoCommentsOutcome w₃ (.error e w₄) →
      RunInOutcome target root w (.error e w₄)
  | noCommentsSayError (ncCode : UInt32) (e : IO.Error) (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsRan 0 w₂ w₃ →
      NoCommentsGateRan ncCode w₃ w₄ →
      sayNoCommentsResult (localSteps target root) ncCode w₄ = .error e w₅ →
      RunInOutcome target root w (.error e w₅)
  | completed (ncCode : UInt32) (w₁ w₂ w₃ w₄ w₅ : ST.Internal.Void IO.RealWorld) :
      StepsAllZero (localSteps target root) w w₁ →
      RequiredTheoremsRan target 0 w₁ w₂ →
      UnusedImportsRan 0 w₂ w₃ →
      NoCommentsGateRan ncCode w₃ w₄ →
      sayNoCommentsResult (localSteps target root) ncCode w₄ = .ok () w₅ →
      RunInOutcome target root w (.ok (if ncCode == 0 then 0 else 1) w₅)

theorem runIn_outcome (target root : String) (w : ST.Internal.Void IO.RealWorld) :
    RunInOutcome target root w (runIn target root w) := by
  unfold runIn
  have hst := runSteps_outcome (localSteps target root) w
  cases hr : runSteps runStep (localSteps target root) w with
  | error e w₁ =>
    rw [io_bind_error hr]
    rw [hr] at hst
    cases hst with
    | errored pre post step _ w₀ _ heq hpre herr =>
      exact .lakeError pre post step e w₀ w₁ heq hpre herr
  | ok r w₁ =>
    rw [io_bind_ok hr]
    rw [hr] at hst
    cases r with
    | some p =>
      dsimp only
      cases hst with
      | failed pre post step code w₀ _ heq hpre hran hne =>
        cases hs : sayResult (localSteps target root) (some (step, code)) w₁ with
        | error e w₂ =>
          rw [io_bind_error hs]
          exact .lakeFailedSayError pre post step code e w₀ w₁ w₂ heq hpre hran hne hs
        | ok u w₂ =>
          cases u
          rw [io_bind_ok hs]
          exact .lakeFailed pre post step code w₀ w₁ w₂ heq hpre hran hne hs
    | none =>
      dsimp only
      cases hst with
      | allZero _ hall =>
        have hreqo := runRequiredTheorems_outcome target w₁
        cases hreq : runRequiredTheorems target w₁ with
        | error e w₂ =>
          rw [io_bind_error hreq]
          rw [hreq] at hreqo
          exact .requiredError e w₁ w₂ hall hreqo
        | ok reqCode w₂ =>
          rw [io_bind_ok hreq]
          have hreqRan := runRequiredTheorems_ok target reqCode w₁ w₂ hreq
          by_cases hreqZero : reqCode = 0
          · subst hreqZero
            have hne : ((0 : UInt32) != 0) = false := rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have huio := runUnusedImports_outcome w₂
            cases hui : runUnusedImports w₂ with
            | error e w₃ =>
              rw [io_bind_error hui]
              rw [hui] at huio
              exact .unusedImportsError e w₁ w₂ w₃ hall hreqRan huio
            | ok uiCode w₃ =>
              rw [io_bind_ok hui]
              have huiRan := runUnusedImports_ok uiCode w₂ w₃ hui
              by_cases huiZero : uiCode = 0
              · subst huiZero
                have hneUi : ((0 : UInt32) != 0) = false := rfl
                simp only [hneUi, Bool.false_eq_true, ↓reduceIte]
                have hnco := runNoComments_outcome w₃
                cases hnc : runNoComments w₃ with
                | error e w₄ =>
                  rw [io_bind_error hnc]
                  rw [hnc] at hnco
                  exact .noCommentsError e w₁ w₂ w₃ w₄ hall hreqRan huiRan hnco
                | ok ncCode w₄ =>
                  rw [io_bind_ok hnc]
                  have hgate := runNoComments_ok ncCode w₃ w₄ hnc
                  cases hs : sayNoCommentsResult (localSteps target root) ncCode w₄ with
                  | error e w₅ =>
                    rw [io_bind_error hs]
                    exact .noCommentsSayError ncCode e w₁ w₂ w₃ w₄ w₅ hall hreqRan huiRan hgate hs
                  | ok u w₅ =>
                    cases u
                    rw [io_bind_ok hs]
                    exact .completed ncCode w₁ w₂ w₃ w₄ w₅ hall hreqRan huiRan hgate hs
              · have hneUi : (uiCode != 0) = true := by simp [huiZero]
                simp only [hneUi, ↓reduceIte]
                cases hs : sayUnusedImportsResult uiCode w₃ with
                | error e w₄ =>
                  rw [io_bind_error hs]
                  exact .unusedImportsFailedSayError uiCode e w₁ w₂ w₃ w₄ hall hreqRan huiRan huiZero hs
                | ok u w₄ =>
                  cases u
                  rw [io_bind_ok hs]
                  exact .unusedImportsFailed uiCode w₁ w₂ w₃ w₄ hall hreqRan huiRan huiZero hs
          · have hne : (reqCode != 0) = true := by simp [hreqZero]
            simp only [hne, ↓reduceIte]
            cases hs : sayRequiredResult reqCode w₂ with
            | error e w₃ =>
              rw [io_bind_error hs]
              exact .requiredFailedSayError reqCode e w₁ w₂ w₃ hall hreqRan hreqZero hs
            | ok u w₃ =>
              cases u
              rw [io_bind_ok hs]
              exact .requiredFailed reqCode w₁ w₂ w₃ hall hreqRan hreqZero hs

theorem runIn_zero (target root : String) (w w' : ST.Internal.Void IO.RealWorld)
    (h : runIn target root w = .ok 0 w') :
    ∃ w₁ w₂ w₃ w₄, StepsAllZero (localSteps target root) w w₁ ∧
      RequiredTheoremsRan target 0 w₁ w₂ ∧
      UnusedImportsRan 0 w₂ w₃ ∧
      NoCommentsGateRan 0 w₃ w₄ ∧
      sayNoCommentsResult (localSteps target root) 0 w₄ = .ok () w' := by
  have haux : ∀ res, RunInOutcome target root w res → res = .ok 0 w' →
      ∃ w₁ w₂ w₃ w₄, StepsAllZero (localSteps target root) w w₁ ∧
        RequiredTheoremsRan target 0 w₁ w₂ ∧
        UnusedImportsRan 0 w₂ w₃ ∧
        NoCommentsGateRan 0 w₃ w₄ ∧
        sayNoCommentsResult (localSteps target root) 0 w₄ = .ok () w' := by
    intro res ho heq
    cases ho with
    | lakeError => cases heq
    | lakeFailedSayError => cases heq
    | requiredError => cases heq
    | requiredFailedSayError => cases heq
    | unusedImportsError => cases heq
    | unusedImportsFailedSayError => cases heq
    | noCommentsError => cases heq
    | noCommentsSayError => cases heq
    | lakeFailed =>
      have hc := (EST.Out.ok.inj heq).1
      cases hc
    | requiredFailed =>
      have hc := (EST.Out.ok.inj heq).1
      cases hc
    | unusedImportsFailed =>
      have hc := (EST.Out.ok.inj heq).1
      cases hc
    | completed ncCode w₁ w₂ w₃ w₄ _ hall hreq hui hgate hsay =>
      obtain ⟨hc, rfl⟩ := EST.Out.ok.inj heq
      by_cases hzero : ncCode = 0
      · subst hzero
        exact ⟨w₁, w₂, w₃, w₄, hall, hreq, hui, hgate, hsay⟩
      · simp [hzero] at hc
  exact haux _ (runIn_outcome target root w) h

theorem regularFiles_io (paths : List System.FilePath) (w w' : ST.Internal.Void IO.RealWorld) (files : List System.FilePath)
    (h : regularFiles paths w = .ok files w') :
    (∀ p ∈ files, p ∈ paths ∧ ∃ w₁ w₂, (p.isDir : IO Bool) w₁ = .ok false w₂) ∧
      ∀ p ∈ paths, p ∈ files ∨ ∃ w₁ w₂, (p.isDir : IO Bool) w₁ = .ok true w₂ := by
  induction paths generalizing w w' files with
  | nil =>
    rw [regularFiles] at h
    obtain ⟨rfl, -⟩ := EST.Out.ok.inj h
    simp
  | cons q rest ih =>
    rw [regularFiles] at h
    cases hq : (q.isDir : IO Bool) w with
    | error e w₁ =>
      rw [io_bind_error hq] at h
      cases h
    | ok d w₁ =>
      rw [io_bind_ok hq] at h
      cases hr : regularFiles rest w₁ with
      | error e w₂ =>
        rw [io_bind_error hr] at h
        cases h
      | ok others w₂ =>
        rw [io_bind_ok hr] at h
        obtain ⟨hf, -⟩ := EST.Out.ok.inj h
        obtain ⟨i1, i2⟩ := ih w₁ w₂ others hr
        subst hf
        cases d with
        | true =>
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · obtain ⟨a, b⟩ := i1 p (by simpa using hp)
            exact ⟨List.mem_cons_of_mem _ a, b⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inr ⟨w, w₁, hq⟩
            · rcases i2 p hp with x | x
              · exact .inl (by simpa using x)
              · exact .inr x
        | false =>
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · have hp' : p = q ∨ p ∈ others := by simpa using hp
            rcases hp' with rfl | hp'
            · exact ⟨List.mem_cons_self .., w, w₁, hq⟩
            · obtain ⟨a, b⟩ := i1 p hp'
              exact ⟨List.mem_cons_of_mem _ a, b⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact .inl (by simp)
            · rcases i2 p hp with x | x
              · exact .inl (by simp [x])
              · exact .inr x

theorem checkerFiles_io (w w' : ST.Internal.Void IO.RealWorld) (files : List System.FilePath) (h : checkerFiles w = .ok files w') :
    ∃ sources others w₁, System.FilePath.walkDir "lean" (fun _ => pure true) w = .ok sources w₁ ∧
      regularFiles sources.toList w₁ = .ok others w' ∧
      files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain"].map System.FilePath.mk ++ others := by
  unfold checkerFiles at h
  cases hw : System.FilePath.walkDir "lean" (fun _ => pure true) w with
  | error e w₁ =>
    rw [io_bind_error hw] at h
    cases h
  | ok sources w₁ =>
    rw [io_bind_ok hw] at h
    cases hr : regularFiles sources.toList w₁ with
    | error e w₂ =>
      rw [io_bind_error hr] at h
      cases h
    | ok others w₂ =>
      rw [io_bind_ok hr] at h
      obtain ⟨hf, hw'⟩ := EST.Out.ok.inj h
      subst hw'
      exact ⟨sources, others, w₁, rfl, hr, hf.symm⟩

theorem copyFile_io (target file : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld) (h : copyFile target file w = .ok () w') :
    ∃ bytes w₁ w₂, IO.FS.readBinFile file w₁ = .ok bytes w₂ ∧
      IO.FS.writeBinFile (target / file) bytes w₂ = .ok () w' := by
  unfold copyFile at h
  have hrest : ∀ w₀ : ST.Internal.Void IO.RealWorld, ((do IO.FS.writeBinFile (target / file) (← IO.FS.readBinFile file)) : IO Unit) w₀ =
      .ok () w' → ∃ bytes w₁ w₂, IO.FS.readBinFile file w₁ = .ok bytes w₂ ∧
        IO.FS.writeBinFile (target / file) bytes w₂ = .ok () w' := by
    intro w₀ h₀
    cases hr : IO.FS.readBinFile file w₀ with
    | error e w₁ =>
      rw [io_bind_error hr] at h₀
      cases h₀
    | ok bytes w₁ =>
      rw [io_bind_ok hr] at h₀
      exact ⟨bytes, w₀, w₁, hr, h₀⟩
  cases hp : (target / file).parent with
  | none =>
    simp only [hp] at h
    exact hrest w h
  | some dir =>
    simp only [hp] at h
    cases hm : IO.FS.createDirAll dir w with
    | error e w₁ =>
      rw [io_bind_error hm] at h
      cases h
    | ok u w₁ =>
      rw [io_bind_ok hm] at h
      exact hrest w₁ h

theorem join_relative (target file : System.FilePath) (h : file.isAbsolute = false) :
    target / file = System.FilePath.mk (target.toString ++ System.FilePath.pathSeparator.toString ++ file.toString) := by
  show System.FilePath.join target file = _
  simp [System.FilePath.join, h]

theorem copyAll_io (target : System.FilePath) (files : List System.FilePath) (w w' : ST.Internal.Void IO.RealWorld)
    (h : copyAll target files w = .ok () w') :
    ∀ file ∈ files, ∃ bytes w₁ w₂ w₃, IO.FS.readBinFile file w₁ = .ok bytes w₂ ∧
      IO.FS.writeBinFile (target / file) bytes w₂ = .ok () w₃ := by
  induction files generalizing w with
  | nil => simp
  | cons f rest ih =>
    intro file hf
    rw [copyAll] at h
    cases hc : copyFile target f w with
    | error e w₁ =>
      rw [io_bind_error hc] at h
      cases h
    | ok u w₁ =>
      rw [io_bind_ok hc] at h
      rcases List.mem_cons.mp hf with rfl | hf
      · obtain ⟨bytes, a, b, h1, h2⟩ := copyFile_io target file w w₁ hc
        exact ⟨bytes, a, b, w₁, h1, h2⟩
      · exact ih w₁ h file hf

theorem copyChecker_io (target : System.FilePath) (w w' : ST.Internal.Void IO.RealWorld) (h : copyChecker target w = .ok () w') :
    ∃ files w₁, checkerFiles w = .ok files w₁ ∧
      ∀ file ∈ files, ∃ bytes w₂ w₃ w₄, IO.FS.readBinFile file w₂ = .ok bytes w₃ ∧
        IO.FS.writeBinFile (target / file) bytes w₃ = .ok () w₄ := by
  unfold copyChecker at h
  cases hc : checkerFiles w with
  | error e w₁ =>
    rw [io_bind_error hc] at h
    cases h
  | ok files w₁ =>
    rw [io_bind_ok hc] at h
    exact ⟨files, w₁, rfl, copyAll_io target files w₁ w' h⟩

inductive RunLocalOutcome (w : ST.Internal.Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld UInt32 → Prop where
  | tempDirError (e : IO.Error) (w₁ : ST.Internal.Void IO.RealWorld) :
      IO.FS.createTempDir w = .error e w₁ →
      RunLocalOutcome w (.error e w₁)
  | copyError (target : System.FilePath) (e : IO.Error) (w₁ w₂ w' : ST.Internal.Void IO.RealWorld)
      (res : EST.Out IO.Error IO.RealWorld UInt32) :
      IO.FS.createTempDir w = .ok target w₁ →
      copyChecker target w₁ = .error e w₂ →
      ((∃ u, IO.FS.removeDirAll target w₂ = .ok u w' ∧ res = .error e w') ∨
       (∃ e', IO.FS.removeDirAll target w₂ = .error e' w' ∧ res = .error e' w')) →
      RunLocalOutcome w res
  | currentDirError (target : System.FilePath) (e : IO.Error) (w₁ w₂ w₃ w' : ST.Internal.Void IO.RealWorld)
      (res : EST.Out IO.Error IO.RealWorld UInt32) :
      IO.FS.createTempDir w = .ok target w₁ →
      copyChecker target w₁ = .ok () w₂ →
      IO.currentDir w₂ = .error e w₃ →
      ((∃ u, IO.FS.removeDirAll target w₃ = .ok u w' ∧ res = .error e w') ∨
       (∃ e', IO.FS.removeDirAll target w₃ = .error e' w' ∧ res = .error e' w')) →
      RunLocalOutcome w res
  | ran (target root : System.FilePath) (w₁ w₂ w₃ w₄ w' : ST.Internal.Void IO.RealWorld)
      (bodyRes res : EST.Out IO.Error IO.RealWorld UInt32) :
      IO.FS.createTempDir w = .ok target w₁ →
      copyChecker target w₁ = .ok () w₂ →
      IO.currentDir w₂ = .ok root w₃ →
      RunInOutcome target.toString root.toString w₃ bodyRes →
      ((∃ code, bodyRes = .ok code w₄ ∧ IO.FS.removeDirAll target w₄ = .ok () w' ∧ res = .ok code w') ∨
       (∃ code e', bodyRes = .ok code w₄ ∧ IO.FS.removeDirAll target w₄ = .error e' w' ∧ res = .error e' w') ∨
       (∃ e, bodyRes = .error e w₄ ∧ IO.FS.removeDirAll target w₄ = .ok () w' ∧ res = .error e w') ∨
       (∃ e e', bodyRes = .error e w₄ ∧ IO.FS.removeDirAll target w₄ = .error e' w' ∧ res = .error e' w')) →
      RunLocalOutcome w res

theorem runLocal_outcome (w : ST.Internal.Void IO.RealWorld) :
    RunLocalOutcome w (runLocal w) := by
  unfold runLocal
  cases ht : IO.FS.createTempDir w with
  | error e w₁ =>
    rw [io_bind_error ht]
    exact .tempDirError e w₁ ht
  | ok target w₁ =>
    rw [io_bind_ok ht]
    have hfin := finally_spec
      (do copyChecker target; runIn target.toString (← IO.currentDir).toString)
      (IO.FS.removeDirAll target) w₁
    change RunLocalOutcome w
      ((tryFinally
        (do copyChecker target; runIn target.toString (← IO.currentDir).toString)
        (IO.FS.removeDirAll target)) w₁)
    generalize hfinRes : (tryFinally
        (do copyChecker target; runIn target.toString (← IO.currentDir).toString)
        (IO.FS.removeDirAll target)) w₁ = res at hfin ⊢
    cases hfin with
    | okOk code u w₂ w' hbody hrem =>
      cases u
      cases hc : copyChecker target w₁ with
      | error e w₃ =>
        rw [io_bind_error hc] at hbody
        cases hbody
      | ok u w₃ =>
        cases u
        rw [io_bind_ok hc] at hbody
        cases hd : IO.currentDir w₃ with
        | error e w₄ =>
          rw [io_bind_error hd] at hbody
          cases hbody
        | ok root w₄ =>
          rw [io_bind_ok hd] at hbody
          have hrio := runIn_outcome target.toString root.toString w₄
          rw [hbody] at hrio
          exact .ran target root w₁ w₃ w₄ w₂ w' (.ok code w₂) (.ok code w')
            ht hc hd hrio (.inl ⟨code, rfl, hrem, rfl⟩)
    | okError code e' w₂ w' hbody hrem =>
      cases hc : copyChecker target w₁ with
      | error e w₃ =>
        rw [io_bind_error hc] at hbody
        cases hbody
      | ok u w₃ =>
        cases u
        rw [io_bind_ok hc] at hbody
        cases hd : IO.currentDir w₃ with
        | error e w₄ =>
          rw [io_bind_error hd] at hbody
          cases hbody
        | ok root w₄ =>
          rw [io_bind_ok hd] at hbody
          have hrio := runIn_outcome target.toString root.toString w₄
          rw [hbody] at hrio
          exact .ran target root w₁ w₃ w₄ w₂ w' (.ok code w₂) (.error e' w')
            ht hc hd hrio (.inr (.inl ⟨code, e', rfl, hrem, rfl⟩))
    | errorOk e u w₂ w' hbody hrem =>
      cases u
      cases hc : copyChecker target w₁ with
      | error e0 w₃ =>
        rw [io_bind_error hc] at hbody
        obtain ⟨he, hw⟩ := EST.Out.error.inj hbody
        subst he; subst hw
        exact .copyError target e0 w₁ w₃ w' (.error e0 w') ht hc (.inl ⟨(), hrem, rfl⟩)
      | ok u w₃ =>
        cases u
        rw [io_bind_ok hc] at hbody
        cases hd : IO.currentDir w₃ with
        | error e0 w₄ =>
          rw [io_bind_error hd] at hbody
          obtain ⟨he, hw⟩ := EST.Out.error.inj hbody
          subst he; subst hw
          exact .currentDirError target e0 w₁ w₃ w₄ w' (.error e0 w') ht hc hd (.inl ⟨(), hrem, rfl⟩)
        | ok root w₄ =>
          rw [io_bind_ok hd] at hbody
          have hrio := runIn_outcome target.toString root.toString w₄
          rw [hbody] at hrio
          exact .ran target root w₁ w₃ w₄ w₂ w' (.error e w₂) (.error e w')
            ht hc hd hrio (.inr (.inr (.inl ⟨e, rfl, hrem, rfl⟩)))
    | errorError e e' w₂ w' hbody hrem =>
      cases hc : copyChecker target w₁ with
      | error e0 w₃ =>
        rw [io_bind_error hc] at hbody
        obtain ⟨he, hw⟩ := EST.Out.error.inj hbody
        subst he; subst hw
        exact .copyError target e0 w₁ w₃ w' (.error e' w') ht hc (.inr ⟨e', hrem, rfl⟩)
      | ok u w₃ =>
        cases u
        rw [io_bind_ok hc] at hbody
        cases hd : IO.currentDir w₃ with
        | error e0 w₄ =>
          rw [io_bind_error hd] at hbody
          obtain ⟨he, hw⟩ := EST.Out.error.inj hbody
          subst he; subst hw
          exact .currentDirError target e0 w₁ w₃ w₄ w' (.error e' w') ht hc hd (.inr ⟨e', hrem, rfl⟩)
        | ok root w₄ =>
          rw [io_bind_ok hd] at hbody
          have hrio := runIn_outcome target.toString root.toString w₄
          rw [hbody] at hrio
          exact .ran target root w₁ w₃ w₄ w₂ w' (.error e w₂) (.error e' w')
            ht hc hd hrio (.inr (.inr (.inr ⟨e, e', rfl, hrem, rfl⟩)))

theorem runLocal_zero (w w' : ST.Internal.Void IO.RealWorld) (h : runLocal w = .ok 0 w') :
    ∃ target root w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈,
      IO.FS.createTempDir w = .ok target w₁ ∧
      copyChecker target w₁ = .ok () w₂ ∧
      IO.currentDir w₂ = .ok root w₃ ∧
      StepsAllZero (localSteps target.toString root.toString) w₃ w₄ ∧
      RequiredTheoremsRan target.toString 0 w₄ w₅ ∧
      UnusedImportsRan 0 w₅ w₆ ∧
      NoCommentsGateRan 0 w₆ w₇ ∧
      sayNoCommentsResult (localSteps target.toString root.toString) 0 w₇ = .ok () w₈ ∧
      IO.FS.removeDirAll target w₈ = .ok () w' := by
  have haux : ∀ res, RunLocalOutcome w res → res = .ok 0 w' →
      ∃ target root w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈,
        IO.FS.createTempDir w = .ok target w₁ ∧
        copyChecker target w₁ = .ok () w₂ ∧
        IO.currentDir w₂ = .ok root w₃ ∧
        StepsAllZero (localSteps target.toString root.toString) w₃ w₄ ∧
        RequiredTheoremsRan target.toString 0 w₄ w₅ ∧
        UnusedImportsRan 0 w₅ w₆ ∧
        NoCommentsGateRan 0 w₆ w₇ ∧
        sayNoCommentsResult (localSteps target.toString root.toString) 0 w₇ = .ok () w₈ ∧
        IO.FS.removeDirAll target w₈ = .ok () w' := by
    intro res ho heq
    cases ho with
    | tempDirError => cases heq
    | copyError _ _ _ _ _ _ _ _ hfin =>
      rcases hfin with ⟨_, _, hres⟩ | ⟨_, _, hres⟩ <;> (rw [hres] at heq; cases heq)
    | currentDirError _ _ _ _ _ _ _ _ _ _ hfin =>
      rcases hfin with ⟨_, _, hres⟩ | ⟨_, _, hres⟩ <;> (rw [hres] at heq; cases heq)
    | ran target root w₁ w₂ w₃ w₄ _ bodyRes _ ht hc hd hrio hfin =>
      rcases hfin with ⟨code, hbr, hrem, hres⟩ | ⟨_, _, _, _, hres⟩ | ⟨_, _, _, hres⟩ | ⟨_, _, _, _, hres⟩
      · rw [hres] at heq
        obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj heq
        have hauxIn : ∀ bres, RunInOutcome target.toString root.toString w₃ bres → bres = .ok 0 w₄ →
            ∃ w₅ w₆ w₇ w₈, StepsAllZero (localSteps target.toString root.toString) w₃ w₅ ∧
              RequiredTheoremsRan target.toString 0 w₅ w₆ ∧
              UnusedImportsRan 0 w₆ w₇ ∧
              NoCommentsGateRan 0 w₇ w₈ ∧
              sayNoCommentsResult (localSteps target.toString root.toString) 0 w₈ = .ok () w₄ := by
          intro bres hr hb
          cases hr with
          | lakeError => cases hb
          | lakeFailedSayError => cases hb
          | requiredError => cases hb
          | requiredFailedSayError => cases hb
          | unusedImportsError => cases hb
          | unusedImportsFailedSayError => cases hb
          | noCommentsError => cases hb
          | noCommentsSayError => cases hb
          | lakeFailed =>
            have hc := (EST.Out.ok.inj hb).1
            cases hc
          | requiredFailed =>
            have hc := (EST.Out.ok.inj hb).1
            cases hc
          | unusedImportsFailed =>
            have hc := (EST.Out.ok.inj hb).1
            cases hc
          | completed ncCode w₅ w₆ w₇ w₈ _ hall hreq hui hgate hsay =>
            obtain ⟨hc, rfl⟩ := EST.Out.ok.inj hb
            by_cases hzero : ncCode = 0
            · subst hzero
              exact ⟨w₅, w₆, w₇, w₈, hall, hreq, hui, hgate, hsay⟩
            · simp [hzero] at hc
        obtain ⟨w₅, w₆, w₇, w₈, hall, hreq, hui, hgate, hsay⟩ := hauxIn bodyRes hrio hbr
        exact ⟨target, root, w₁, w₂, w₃, w₅, w₆, w₇, w₈, w₄, ht, hc, hd, hall, hreq, hui, hgate, hsay, hrem⟩
      · rw [hres] at heq; cases heq
      · rw [hres] at heq; cases heq
      · rw [hres] at heq; cases heq
  exact haux _ (runLocal_outcome w) h

theorem main_zero (args : List String) (w w' : ST.Internal.Void IO.RealWorld) (h : _root_.main args w = .ok 0 w') :
    args = ["local"] ∧ runLocal w = .ok 0 w' := by
  unfold _root_.main at h
  split at h
  · exact ⟨rfl, h⟩
  · exfalso
    cases he : IO.eprintln "usage: lean --run lean/Regula/DiagnosticsGate.lean local" w with
    | error e w₁ =>
      rw [io_bind_error he] at h
      cases h
    | ok u w₁ =>
      rw [io_bind_ok he] at h
      have := (EST.Out.ok.inj h).1
      exact absurd this (by decide)

theorem fullVariable_eq : fullVariable = Regula.Shell.fullVariable := by rfl

theorem proofVariable_eq : proofVariable = Regula.Shell.proofVariable := by rfl

theorem shardVariable_eq : shardVariable = Regula.Shell.shardVariable := by rfl

theorem receiptOutVariable_eq : receiptOutVariable = Regula.Shell.receiptOutVariable := by rfl

theorem builtModulesVariable_eq : builtModulesVariable = "REGULA_BUILT_MODULES" := by rfl

theorem requiredModulesTarget_eq : requiredModulesTarget = "@/RegulaSpecification:modules" := by rfl

theorem requiredGateFile_eq : requiredGateFile = "RequiredGate.lean" := by rfl

theorem builtModulesFileName_eq : builtModulesFileName = "specification-built-modules.json" := by rfl

theorem noCommentsVersion_eq : noCommentsVersion = "v0.7.0" := by rfl

theorem noCommentsArgs_eq (baseRef : String) : noCommentsArgs baseRef = noCommentsArgsSpec baseRef := by rfl

theorem noCommentsTargets_eq :
    NoCommentsTarget.darwinArm64.asset = "no-comments-darwin-arm64" ∧
    NoCommentsTarget.darwinArm64.sha256 = expectedSha256Spec .darwinArm64 ∧
    NoCommentsTarget.linuxX86_64.asset = "no-comments-linux-x86_64" ∧
    NoCommentsTarget.linuxX86_64.sha256 = expectedSha256Spec .linuxX86_64 ∧
    NoCommentsTarget.darwinArm64.url =
      "https://github.com/rbeauchamp/lean-no-comments/releases/download/v0.7.0/no-comments-darwin-arm64" ∧
    NoCommentsTarget.linuxX86_64.url =
      "https://github.com/rbeauchamp/lean-no-comments/releases/download/v0.7.0/no-comments-linux-x86_64" := by
  decide +kernel

theorem hostNoCommentsTarget_darwin_iff :
    hostNoCommentsTarget? = some .darwinArm64 ↔
      System.Platform.isOSX = true ∧ System.Platform.target.startsWith "arm64-" = true := by
  unfold hostNoCommentsTarget?
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp [h]
  · rename_i h
    simp only [Bool.and_eq_true, not_and] at h
    split
    · simp only [Option.some.injEq, reduceCtorEq, false_iff, not_and]
      exact h
    · simp only [reduceCtorEq, false_iff, not_and]
      exact h

theorem hostNoCommentsTarget_linux_iff :
    hostNoCommentsTarget? = some .linuxX86_64 ↔
      System.Platform.isOSX = false ∧ System.Platform.isLinux = true ∧
        System.Platform.target.startsWith "x86_64-" = true := by
  unfold hostNoCommentsTarget?
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    simp [h.1]
  · rename_i h1
    split
    · rename_i h2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      simp [h2]
    · rename_i h2
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at h2
      simp only [reduceCtorEq, false_iff, not_and]
      intro ho hl
      exact h2 ⟨ho, hl⟩

theorem hostNoCommentsTarget_darwin (hOsx : System.Platform.isOSX = true)
    (hArch : System.Platform.target.startsWith "arm64-" = true) :
    hostNoCommentsTarget? = some .darwinArm64 :=
  hostNoCommentsTarget_darwin_iff.mpr ⟨hOsx, hArch⟩

theorem hostNoCommentsTarget_linux (hOsx : System.Platform.isOSX = false)
    (hLinux : System.Platform.isLinux = true)
    (hArch : System.Platform.target.startsWith "x86_64-" = true) :
    hostNoCommentsTarget? = some .linuxX86_64 :=
  hostNoCommentsTarget_linux_iff.mpr ⟨hOsx, hLinux, hArch⟩

theorem localSteps_eq (checker root : String) :
    localSteps checker root =
      [⟨["clean"], "specification", none⟩,
        ⟨["build", "lint"], checker, none⟩,
        ⟨["exe", "lint", "standard-logical"], checker, some root⟩,
        ⟨["build", "--wfail"], ".", none⟩,
        ⟨["build", "--wfail", "Regula", "lint", "verify_shards"], ".", none⟩,
        ⟨["lint"], ".", none⟩,
        ⟨["build", "--wfail"], "specification", none⟩,
        ⟨["lint"], "specification", none⟩,
        ⟨["build", "--wfail", "LeanIntent.Implementation.Read", "LeanIntent.Required.Read"], "specification", none⟩] := by rfl

theorem localSteps_full (checker root : String) :
    ∀ s ∈ localSteps checker root,
      s.full = if s.arguments = ["exe", "lint", "standard-logical"] then some root else none := by
  simp [localSteps]

theorem runStep_spawns (step : Step) :
    runStep step = (do
      announce step
      let child ← IO.Process.spawn (stepRequest step)
      child.wait) :=
  by rfl

theorem runRequiredCheckStep_spawns (builtPath : System.FilePath) :
    runRequiredCheckStep builtPath = (do
      let child ← IO.Process.spawn (requiredCheckRequestSpec builtPath)
      child.wait) :=
  by rfl

theorem runNoCommentsStep_spawns (bin : System.FilePath) (baseRef : String) :
    runNoCommentsStep bin baseRef = (do
      let child ← IO.Process.spawn (noCommentsRequestSpec bin baseRef)
      child.wait) :=
  by rfl

end RegulaSpecification.GateProgram
