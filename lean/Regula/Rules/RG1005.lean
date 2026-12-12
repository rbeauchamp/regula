module

public import Regula.Rule

public section

namespace Regula.Rules.RG1005

open Regula.Closed

def kernelOnlyInjEqGuidance : Guidance :=
  { text := "compiler-generated *.injEq theorems depend on propext via Eq.propIntro; under the \
      proof verdict, disable generation with set_option genInjectivity false or \
      -DgenInjectivity=false (RG1010 refuses genInjectivity options in the full gate), remove \
      any other logical axiom dependency to stay within kernel-only, or run with choice-free \
      (propext, Quot.sound) or standard-logical (also Classical.choice) if intended"
    nonblank := by simp [Char.isWhitespace] }

def kernelOnlyChoiceFreeGuidance : Guidance :=
  { text := "remove the dependency on logical axioms to stay within kernel-only, or run with \
      choice-free (propext, Quot.sound) or standard-logical (also Classical.choice) if intended"
    nonblank := by simp [Char.isWhitespace] }

def kernelOnlyChoiceGuidance : Guidance :=
  { text := "remove the dependency on logical axioms to stay within kernel-only, or run with \
      standard-logical if Classical.choice is intended (choice-free also refuses Classical.choice; \
      to avoid it, supply constructive Decidable instances or take [Decidable p] parameters \
      instead of Classical.propDecidable)"
    nonblank := by simp [Char.isWhitespace] }

def choiceFreeGuidance : Guidance :=
  { text := "avoid Classical.choice (supply constructive Decidable instances, take [Decidable p] \
      parameters instead of Classical.propDecidable, or write constructive proofs) to stay within \
      choice-free, or run with standard-logical if classical choice is intended"
    nonblank := by simp [Char.isWhitespace] }

def unprofiledGuidance : Guidance :=
  { text := "remove the dependency on axioms outside the configured profile (kernel-only, choice-free, \
      or standard-logical); sorryAx, native-proof, and non-standard axioms are refused by every profile"
    nonblank := by simp [Char.isWhitespace] }

def isInjEqDecl {i : Input} (t : Tables i) (d : Decl) : Bool :=
  match d.name with
  | .str ctor "injEq" =>
    d.kind == .theorem && (t.index[ctor]?).any (·.kind == .constructor)
  | _ => false

def profileGuidance {i : Input} (t : Tables i) (d : Decl) (excess : List Lean.Name) : Guidance :=
  match i.profile with
  | .kernelOnly =>
    if excess.all (t.admits .choiceFree) then
      if isInjEqDecl t d && excess.contains ``propext then kernelOnlyInjEqGuidance
      else kernelOnlyChoiceFreeGuidance
    else if excess.all (t.admits .standardLogical) then kernelOnlyChoiceGuidance
    else unprofiledGuidance
  | .choiceFree =>
    if excess.all (t.admits .standardLogical) then choiceFreeGuidance
    else unprofiledGuidance
  | .standardLogical => unprofiledGuidance

def check {i : Input} (t : Tables i) : List Violation :=
  t.claimed.filterMap fun d =>
    let excess := (t.axiomSet d.name).filter (!t.admits i.profile ·)
    if !excess.isEmpty then
      some (violation d s!"depends on {excess}, outside the profile" (profileGuidance t d excess))
    else none

@[expose] def rule : Rule := { spelling := "RG1005", tier := .tier1, check := check }

end Regula.Rules.RG1005
