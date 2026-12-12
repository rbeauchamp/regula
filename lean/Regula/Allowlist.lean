module

public import Lean.Data.Json.Parser

public section

namespace Regula.Closed

open Lean (Json JsonNumber Name)

def allowlistSchemaVersion : Nat := 1

def allowlistFileName : String := ".regula-allow.json"

inductive Tier where
  | tier1
  | tier2
  deriving DecidableEq, Repr

inductive Tier2Rule where
  | rg3010
  deriving DecidableEq, Repr, Hashable

namespace Tier2Rule

def spelling : Tier2Rule → String
  | .rg3010 => "RG3010"

def ofSpelling? : String → Option Tier2Rule
  | "RG3010" => some .rg3010
  | _ => none

end Tier2Rule

@[expose] def tier2RuleSpellings : List String :=
  ["RG3010"]

def exactModuleChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

def exactModuleComponent (s : String) : Bool :=
  !s.isEmpty && s.toList.all exactModuleChar

def exactModuleName : Name → Bool
  | .anonymous => false
  | .num _ _ => false
  | .str .anonymous s => exactModuleComponent s
  | .str (.str q t) s => exactModuleName (.str q t) && exactModuleComponent s
  | .str (.num _ _) _ => false

theorem exactModuleName_str_of_exact {p : Name} {s : String}
    (hp : exactModuleName p = true) (hs : exactModuleComponent s = true) :
    exactModuleName (.str p s) = true := by
  cases p with
  | anonymous => simp [exactModuleName] at hp
  | num _ _ => simp [exactModuleName] at hp
  | str q t => simp [exactModuleName, hp, hs]

theorem exactModuleName_foldl_str :
    ∀ (parts : List String) (acc : Name),
      exactModuleName acc = true →
      parts.all exactModuleComponent = true →
      exactModuleName (parts.foldl Name.str acc) = true
  | [], _, hacc, _ => hacc
  | p :: rest, acc, hacc, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact exactModuleName_foldl_str rest (.str acc p)
      (exactModuleName_str_of_exact hacc hall.1) hall.2

def parseExactModuleName (s : String) : Option Name :=
  if s.isEmpty then none
  else
    match (s.toList.splitOn '.').map String.ofList with
    | [] => none
    | head :: tail =>
      if exactModuleComponent head && tail.all exactModuleComponent then
        some (tail.foldl Name.str (.str .anonymous head))
      else none

theorem parseExactModuleName_exact {s : String} {n : Name}
    (h : parseExactModuleName s = some n) : exactModuleName n = true := by
  unfold parseExactModuleName at h
  split at h
  · cases h
  · cases hp : (s.toList.splitOn '.').map String.ofList with
    | nil => simp [hp] at h
    | cons head tail =>
      simp only [hp] at h
      split at h
      · rename_i hall
        cases h
        simp only [Bool.and_eq_true] at hall
        exact exactModuleName_foldl_str tail (.str .anonymous head) hall.1 hall.2
      · cases h

def isNonBlank (s : String) : Bool :=
  s.toList.any (!·.isWhitespace)

structure AllowEntry where
  rule : Tier2Rule
  module : Name
  imported : Name
  reason : String
  moduleExact : exactModuleName module = true
  importedExact : exactModuleName imported = true
  reasonNonBlank : isNonBlank reason = true

instance : DecidableEq AllowEntry := fun a b =>
  if h1 : a.rule = b.rule then
    if h2 : a.module = b.module then
      if h3 : a.imported = b.imported then
        if h4 : a.reason = b.reason then
          isTrue (by
            cases a
            cases b
            cases h1
            cases h2
            cases h3
            cases h4
            rfl)
        else isFalse (fun h => h4 (congrArg AllowEntry.reason h))
      else isFalse (fun h => h3 (congrArg AllowEntry.imported h))
    else isFalse (fun h => h2 (congrArg AllowEntry.module h))
  else isFalse (fun h => h1 (congrArg AllowEntry.rule h))

def expectedAllowFileKeys : List String :=
  ["schema_version", "allow"]

def expectedAllowEntryKeys : List String :=
  ["rule", "module", "imported", "reason"]

def allowKeysUnique : List String → Bool
  | [] => true
  | k :: rest => !rest.contains k && allowKeysUnique rest

def allowEntryKey (e : AllowEntry) : Tier2Rule × Name × Name :=
  (e.rule, e.module, e.imported)

def allowEntriesDistinct : List AllowEntry → Bool
  | [] => true
  | e :: rest =>
    !rest.any (fun other => allowEntryKey other == allowEntryKey e) && allowEntriesDistinct rest

def decodeAllowNatField (pairs : List (String × Json)) (key : String) : Except String Nat :=
  match pairs.lookup key with
  | some (.num jn) =>
    match jn.mantissa, jn.exponent with
    | .ofNat n, 0 => .ok n
    | _, _ => .error s!"allowlist field {key} must be a non-negative integer"
  | some _ => .error s!"allowlist field {key} must be a non-negative integer"
  | none => .error s!"allowlist missing required field {key}"

def decodeAllowStrField (pairs : List (String × Json)) (key : String) : Except String String :=
  match pairs.lookup key with
  | some (.str s) => .ok s
  | some _ => .error s!"allowlist field {key} must be a string"
  | none => .error s!"allowlist missing required field {key}"

def decodeAllowEntry (j : Json) : Except String AllowEntry :=
  match j with
  | .obj kvs =>
    let pairs := kvs.toList
    let keys := pairs.map (·.1)
    if !allowKeysUnique keys then
      .error "allowlist entry contains duplicate JSON keys"
    else if !keys.all (expectedAllowEntryKeys.contains ·) then
      .error "allowlist entry contains unknown JSON key"
    else if keys.length != expectedAllowEntryKeys.length then
      .error "allowlist entry is missing required fields"
    else
      match decodeAllowStrField pairs "rule", decodeAllowStrField pairs "module",
          decodeAllowStrField pairs "imported", decodeAllowStrField pairs "reason" with
      | .error e, _, _, _ => .error e
      | _, .error e, _, _ => .error e
      | _, _, .error e, _ => .error e
      | _, _, _, .error e => .error e
      | .ok ruleStr, .ok modStr, .ok impStr, .ok reason =>
        match Tier2Rule.ofSpelling? ruleStr with
        | none =>
          .error s!"allowlist rule {ruleStr.quote} is not an allowlistable Tier-2 rule (only Tier-2 rules may be allowlisted; Tier-1 rules cannot be suppressed)"
        | some rule =>
          match hmod : parseExactModuleName modStr with
          | none =>
            .error s!"allowlist module {modStr.quote} is not an exact Lean module name (wildcards are forbidden)"
          | some modName =>
            match himp : parseExactModuleName impStr with
            | none =>
              .error s!"allowlist imported module {impStr.quote} is not an exact Lean module name (wildcards are forbidden)"
            | some impName =>
              if hr : isNonBlank reason = true then
                .ok {
                  rule
                  module := modName
                  imported := impName
                  reason
                  moduleExact := parseExactModuleName_exact hmod
                  importedExact := parseExactModuleName_exact himp
                  reasonNonBlank := hr
                }
              else
                .error "allowlist entry reason must be non-empty and non-blank"
  | _ => .error "allowlist entry must be a JSON object"

def decodeAllowEntries : List Json → Except String (List AllowEntry)
  | [] => .ok []
  | j :: rest =>
    match decodeAllowEntry j with
    | .error e => .error e
    | .ok entry =>
      match decodeAllowEntries rest with
      | .error e => .error e
      | .ok tail => .ok (entry :: tail)

def decodeAllowlistJson (j : Json) : Except String (List AllowEntry) :=
  match j with
  | .obj kvs =>
    let pairs := kvs.toList
    let keys := pairs.map (·.1)
    if !allowKeysUnique keys then
      .error "allowlist contains duplicate JSON keys"
    else if !keys.all (expectedAllowFileKeys.contains ·) then
      .error "allowlist contains unknown top-level JSON key"
    else if keys.length != expectedAllowFileKeys.length then
      .error "allowlist is missing required top-level fields"
    else
      match decodeAllowNatField pairs "schema_version" with
      | .error e => .error e
      | .ok sv =>
        if sv != allowlistSchemaVersion then
          .error s!"allowlist schema_version must be {allowlistSchemaVersion}, got {sv}"
        else
          match pairs.lookup "allow" with
          | some (.arr items) =>
            match decodeAllowEntries items.toList with
            | .error e => .error e
            | .ok entries =>
              if !allowEntriesDistinct entries then
                .error "allowlist contains duplicate (rule, module, imported) entries"
              else
                .ok entries
          | some _ => .error "allowlist field allow must be a JSON array"
          | none => .error "allowlist missing required field allow"
  | _ => .error "allowlist must be a JSON object"

def parseAllowlist (raw : String) : Except String (List AllowEntry) :=
  match Json.parse raw with
  | .error e => .error s!"failed to parse JSON: {e}"
  | .ok j => decodeAllowlistJson j

end Regula.Closed
