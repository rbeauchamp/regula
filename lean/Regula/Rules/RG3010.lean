module

public import Regula.Rule

public section

namespace Regula.Rules.RG3010

open Regula.Closed

def unusedFixGuidance : Guidance :=
  { text := "remove the unused direct import from this module; if the import is an intentional \
      re-export hub or elaboration-only import, add an exact RG3010 entry (rule, module, imported, \
      and a non-empty reason; no wildcards) to .regula-allow.json"
    nonblank := by simp [Char.isWhitespace] }

def staleAllowGuidance : Guidance :=
  { text := "remove the stale RG3010 entry from .regula-allow.json because no matching unused \
      direct import was observed in this build"
    nonblank := by simp [Char.isWhitespace] }

def check {i : Input} (_ : Tables i) : List Violation :=
  let claimedSet := setOf i.modules
  let modFileSet := setOf i.moduleFiles
  let activeUnused := i.unusedImports.filter fun u =>
    claimedSet.contains u.module && modFileSet.contains u.module
  let allowPairs := setOfPairs ((i.allowlist.filter fun a => a.rule == .rg3010).map fun a => (a.module, a.imported))
  let unusedPairs := setOfPairs (activeUnused.map fun u => (u.module, u.imported))
  let unusedViolations := activeUnused.filterMap fun u =>
    if !allowPairs.contains (u.module, u.imported) then
      some { subject := .moduleImport u.module u.imported
             detail := s!"unused direct import ({formatDirectImport u.imported u.isExported u.isMeta})"
             guidance := unusedFixGuidance }
    else none
  let staleViolations := i.allowlist.filterMap fun a =>
    if a.rule == .rg3010 && !unusedPairs.contains (a.module, a.imported) then
      some { subject := .moduleImport a.module a.imported
             detail := "stale .regula-allow.json entry (no unused direct import observed)"
             guidance := staleAllowGuidance }
    else none
  unusedViolations ++ staleViolations

@[expose] def rule : Rule := { spelling := "RG3010", tier := .tier2, check := check }

end Regula.Rules.RG3010
