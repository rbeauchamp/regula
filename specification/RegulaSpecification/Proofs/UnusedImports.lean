module

public import Lean.ExtraModUses
public import Regula.UnusedImports
import all Regula.UnusedImports

@[expose] public section

namespace RegulaSpecification.UnusedImports

open Lean (ConstantInfo Environment Expr Import ModuleData ModuleIdx Name)
open Regula.UnusedImports

structure CapSpec where
  dataPriv : Nat → Prop
  dataPub : Nat → Prop
  irRuntime : Nat → Prop
  irComptime : Nat → Prop

namespace CapSpec

def empty : CapSpec where
  dataPriv _ := False
  dataPub _ := False
  irRuntime _ := False
  irComptime _ := False

def union (a b : CapSpec) : CapSpec where
  dataPriv j := a.dataPriv j ∨ b.dataPriv j
  dataPub j := a.dataPub j ∨ b.dataPub j
  irRuntime j := a.irRuntime j ∨ b.irRuntime j
  irComptime j := a.irComptime j ∨ b.irComptime j

def Covers (avail req : CapSpec) : Prop :=
  (∀ j, req.dataPriv j → avail.dataPriv j) ∧
  (∀ j, req.dataPub j → avail.dataPub j) ∧
  (∀ j, req.irRuntime j → avail.irRuntime j) ∧
  (∀ j, req.irComptime j → avail.irComptime j)

def Equiv (a b : CapSpec) : Prop :=
  (∀ j, a.dataPriv j ↔ b.dataPriv j) ∧
  (∀ j, a.dataPub j ↔ b.dataPub j) ∧
  (∀ j, a.irRuntime j ↔ b.irRuntime j) ∧
  (∀ j, a.irComptime j ↔ b.irComptime j)

def addNeed (n : CapSpec) (j : Nat) (needPub needRuntime needComptime : Bool) : CapSpec where
  dataPriv k := n.dataPriv k ∨ k = j
  dataPub k := if needPub then n.dataPub k ∨ k = j else n.dataPub k
  irRuntime k := if needRuntime then n.irRuntime k ∨ k = j else n.irRuntime k
  irComptime k := if needComptime then n.irComptime k ∨ k = j else n.irComptime k

def clampPhases (selfAvail raw : CapSpec) : CapSpec where
  dataPriv j := raw.dataPriv j
  dataPub j := raw.dataPub j ∧ selfAvail.dataPub j
  irRuntime j := raw.irRuntime j ∧ selfAvail.irRuntime j
  irComptime j := raw.irComptime j ∧ selfAvail.irComptime j

def addRevPreserve (env : Environment) (selfAvail needs : CapSpec) : CapSpec where
  dataPriv j := needs.dataPriv j ∨ (selfAvail.dataPriv j ∧ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true)
  dataPub j := needs.dataPub j
  irRuntime j := needs.irRuntime j ∨ (selfAvail.irRuntime j ∧ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true)
  irComptime j := needs.irComptime j ∨ (selfAvail.irComptime j ∧ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true)

theorem Equiv.refl (a : CapSpec) : a.Equiv a :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem Equiv.symm {a b : CapSpec} (h : a.Equiv b) : b.Equiv a :=
  ⟨fun j => (h.1 j).symm, fun j => (h.2.1 j).symm, fun j => (h.2.2.1 j).symm, fun j => (h.2.2.2 j).symm⟩

theorem Equiv.trans {a b c : CapSpec} (h1 : a.Equiv b) (h2 : b.Equiv c) : a.Equiv c :=
  ⟨fun j => (h1.1 j).trans (h2.1 j), fun j => (h1.2.1 j).trans (h2.2.1 j),
   fun j => (h1.2.2.1 j).trans (h2.2.2.1 j), fun j => (h1.2.2.2 j).trans (h2.2.2.2 j)⟩

theorem Equiv.union {a₁ a₂ b₁ b₂ : CapSpec} (ha : a₁.Equiv a₂) (hb : b₁.Equiv b₂) :
    (a₁.union b₁).Equiv (a₂.union b₂) :=
  ⟨fun j => or_congr (ha.1 j) (hb.1 j),
   fun j => or_congr (ha.2.1 j) (hb.2.1 j),
   fun j => or_congr (ha.2.2.1 j) (hb.2.2.1 j),
   fun j => or_congr (ha.2.2.2 j) (hb.2.2.2 j)⟩

theorem Equiv.covers_iff {a₁ a₂ r₁ r₂ : CapSpec} (ha : a₁.Equiv a₂) (hr : r₁.Equiv r₂) :
    a₁.Covers r₁ ↔ a₂.Covers r₂ := by
  constructor
  · intro h
    exact ⟨fun j hj => (ha.1 j).mp (h.1 j ((hr.1 j).mpr hj)),
      fun j hj => (ha.2.1 j).mp (h.2.1 j ((hr.2.1 j).mpr hj)),
      fun j hj => (ha.2.2.1 j).mp (h.2.2.1 j ((hr.2.2.1 j).mpr hj)),
      fun j hj => (ha.2.2.2 j).mp (h.2.2.2 j ((hr.2.2.2 j).mpr hj))⟩
  · intro h
    exact ⟨fun j hj => (ha.1 j).mpr (h.1 j ((hr.1 j).mp hj)),
      fun j hj => (ha.2.1 j).mpr (h.2.1 j ((hr.2.1 j).mp hj)),
      fun j hj => (ha.2.2.1 j).mpr (h.2.2.1 j ((hr.2.2.1 j).mp hj)),
      fun j hj => (ha.2.2.2 j).mpr (h.2.2.2 j ((hr.2.2.2 j).mp hj))⟩

theorem Equiv.addNeed {a b : CapSpec} (h : a.Equiv b) (j : Nat) (p r c : Bool) :
    (a.addNeed j p r c).Equiv (b.addNeed j p r c) := by
  refine ⟨fun k => or_congr (h.1 k) Iff.rfl, ?_, ?_, ?_⟩
  · cases p <;> intro k <;> simp only [CapSpec.addNeed, Bool.false_eq_true, ↓reduceIte]
    · exact h.2.1 k
    · exact or_congr (h.2.1 k) Iff.rfl
  · cases r <;> intro k <;> simp only [CapSpec.addNeed, Bool.false_eq_true, ↓reduceIte]
    · exact h.2.2.1 k
    · exact or_congr (h.2.2.1 k) Iff.rfl
  · cases c <;> intro k <;> simp only [CapSpec.addNeed, Bool.false_eq_true, ↓reduceIte]
    · exact h.2.2.2 k
    · exact or_congr (h.2.2.2 k) Iff.rfl

theorem Equiv.clampPhases {s₁ s₂ r₁ r₂ : CapSpec} (hs : s₁.Equiv s₂) (hr : r₁.Equiv r₂) :
    (s₁.clampPhases r₁).Equiv (s₂.clampPhases r₂) :=
  ⟨fun j => hr.1 j,
   fun j => and_congr (hr.2.1 j) (hs.2.1 j),
   fun j => and_congr (hr.2.2.1 j) (hs.2.2.1 j),
   fun j => and_congr (hr.2.2.2 j) (hs.2.2.2 j)⟩

theorem Equiv.addRevPreserve {env : Environment} {s₁ s₂ n₁ n₂ : CapSpec}
    (hs : s₁.Equiv s₂) (hn : n₁.Equiv n₂) :
    (addRevPreserve env s₁ n₁).Equiv (addRevPreserve env s₂ n₂) :=
  ⟨fun j => or_congr (hn.1 j) (and_congr (hs.1 j) Iff.rfl),
   fun j => hn.2.1 j,
   fun j => or_congr (hn.2.2.1 j) (and_congr (hs.2.2.1 j) Iff.rfl),
   fun j => or_congr (hn.2.2.2 j) (and_congr (hs.2.2.2 j) Iff.rfl)⟩

theorem union_assoc (a b c : CapSpec) : ((a.union b).union c).Equiv (a.union (b.union c)) :=
  ⟨fun _ => or_assoc, fun _ => or_assoc, fun _ => or_assoc, fun _ => or_assoc⟩

theorem union_comm (a b : CapSpec) : (a.union b).Equiv (b.union a) :=
  ⟨fun _ => or_comm, fun _ => or_comm, fun _ => or_comm, fun _ => or_comm⟩

theorem empty_union (a : CapSpec) : (CapSpec.empty.union a).Equiv a := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp [CapSpec.empty, CapSpec.union]

theorem union_empty (a : CapSpec) : (a.union CapSpec.empty).Equiv a := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp [CapSpec.empty, CapSpec.union]

theorem clampPhases_covers_iff (selfAvail raw : CapSpec) :
    selfAvail.Covers (selfAvail.clampPhases raw) ↔ ∀ j, raw.dataPriv j → selfAvail.dataPriv j :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hj => hj.2, fun _ hj => hj.2, fun _ hj => hj.2⟩⟩

theorem addRevPreserve_preserves_covers (env : Environment) (selfAvail needs : CapSpec)
    (h : selfAvail.Covers needs) :
    selfAvail.Covers (addRevPreserve env selfAvail needs) :=
  ⟨fun j hj => hj.elim (h.1 j) (·.1),
   h.2.1,
   fun j hj => hj.elim (h.2.2.1 j) (·.1),
   fun j hj => hj.elim (h.2.2.2 j) (·.1)⟩

end CapSpec

structure TransSpec where
  pub : Nat → Prop
  priv : Nat → Prop
  metaPub : Nat → Prop
  metaPriv : Nat → Prop

namespace TransSpec

def empty : TransSpec where
  pub _ := False
  priv _ := False
  metaPub _ := False
  metaPriv _ := False

def union (a b : TransSpec) : TransSpec where
  pub j := a.pub j ∨ b.pub j
  priv j := a.priv j ∨ b.priv j
  metaPub j := a.metaPub j ∨ b.metaPub j
  metaPriv j := a.metaPriv j ∨ b.metaPriv j

def Equiv (a b : TransSpec) : Prop :=
  (∀ j, a.pub j ↔ b.pub j) ∧
  (∀ j, a.priv j ↔ b.priv j) ∧
  (∀ j, a.metaPub j ↔ b.metaPub j) ∧
  (∀ j, a.metaPriv j ↔ b.metaPriv j)

def importContrib (imp : Import) (j : Nat) (dep : TransSpec) : TransSpec where
  pub k := imp.isExported = true ∧ imp.isMeta = false ∧ (k = j ∨ dep.pub k)
  priv k :=
    imp.isExported = false ∧
      ((imp.isMeta = false ∧ (k = j ∨ dep.pub k ∨ (imp.importAll = true ∧ dep.priv k))) ∨
       (imp.isMeta = true ∧ imp.importAll = true ∧ k = j))
  metaPub k :=
    imp.isExported = true ∧
      (dep.metaPub k ∨ (imp.isMeta = true ∧ (k = j ∨ dep.pub k)))
  metaPriv k :=
    imp.isExported = false ∧
      (dep.metaPub k ∨
       (imp.isMeta = true ∧ (k = j ∨ dep.pub k)) ∨
       (imp.importAll = true ∧ (k = j ∨ dep.metaPriv k)) ∨
       (imp.isMeta = true ∧ imp.importAll = true ∧ dep.priv k))

def toCap (t : TransSpec) : CapSpec where
  dataPriv j := (t.pub j ∨ t.priv j) ∨ (t.metaPub j ∨ t.metaPriv j)
  dataPub j := t.pub j ∨ t.metaPub j
  irRuntime j := t.pub j ∨ t.priv j
  irComptime j := t.metaPub j ∨ t.metaPriv j

theorem Equiv.refl (a : TransSpec) : a.Equiv a :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem Equiv.symm {a b : TransSpec} (h : a.Equiv b) : b.Equiv a :=
  ⟨fun j => (h.1 j).symm, fun j => (h.2.1 j).symm, fun j => (h.2.2.1 j).symm, fun j => (h.2.2.2 j).symm⟩

theorem Equiv.trans {a b c : TransSpec} (h1 : a.Equiv b) (h2 : b.Equiv c) : a.Equiv c :=
  ⟨fun j => (h1.1 j).trans (h2.1 j), fun j => (h1.2.1 j).trans (h2.2.1 j),
   fun j => (h1.2.2.1 j).trans (h2.2.2.1 j), fun j => (h1.2.2.2 j).trans (h2.2.2.2 j)⟩

theorem Equiv.union {a₁ a₂ b₁ b₂ : TransSpec} (ha : a₁.Equiv a₂) (hb : b₁.Equiv b₂) :
    (a₁.union b₁).Equiv (a₂.union b₂) :=
  ⟨fun j => or_congr (ha.1 j) (hb.1 j),
   fun j => or_congr (ha.2.1 j) (hb.2.1 j),
   fun j => or_congr (ha.2.2.1 j) (hb.2.2.1 j),
   fun j => or_congr (ha.2.2.2 j) (hb.2.2.2 j)⟩

theorem Equiv.importContrib (imp : Import) (j : Nat) {d₁ d₂ : TransSpec} (h : d₁.Equiv d₂) :
    (importContrib imp j d₁).Equiv (importContrib imp j d₂) :=
  ⟨fun k => and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (h.1 k))),
   fun k => and_congr Iff.rfl (or_congr (and_congr Iff.rfl (or_congr Iff.rfl (or_congr (h.1 k) (and_congr Iff.rfl (h.2.1 k))))) Iff.rfl),
   fun k => and_congr Iff.rfl (or_congr (h.2.2.1 k) (and_congr Iff.rfl (or_congr Iff.rfl (h.1 k)))),
   fun k => and_congr Iff.rfl (or_congr (h.2.2.1 k) (or_congr (and_congr Iff.rfl (or_congr Iff.rfl (h.1 k)))
     (or_congr (and_congr Iff.rfl (or_congr Iff.rfl (h.2.2.2 k))) (and_congr Iff.rfl (and_congr Iff.rfl (h.2.1 k))))))⟩

theorem Equiv.toCap {a b : TransSpec} (h : a.Equiv b) : a.toCap.Equiv b.toCap :=
  ⟨fun j => or_congr (or_congr (h.1 j) (h.2.1 j)) (or_congr (h.2.2.1 j) (h.2.2.2 j)),
   fun j => or_congr (h.1 j) (h.2.2.1 j),
   fun j => or_congr (h.1 j) (h.2.1 j),
   fun j => or_congr (h.2.2.1 j) (h.2.2.2 j)⟩

theorem toCap_union (a b : TransSpec) : (a.union b).toCap.Equiv (a.toCap.union b.toCap) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    simp only [TransSpec.union, TransSpec.toCap, CapSpec.union] <;> grind only

end TransSpec

def unionCapSpecs (xs : List (Import × CapSpec)) : CapSpec :=
  xs.foldl (fun acc p => acc.union p.2) CapSpec.empty

theorem unionCapSpecs_foldl (init : CapSpec) (xs : List (Import × CapSpec)) :
    (xs.foldl (fun acc p => acc.union p.2) init).Equiv (init.union (unionCapSpecs xs)) := by
  induction xs generalizing init with
  | nil =>
    exact (CapSpec.union_empty init).symm
  | cons x rest ih =>
    unfold unionCapSpecs
    simp only [List.foldl_cons]
    refine (ih (init.union x.2)).trans ?_
    refine (CapSpec.union_assoc init x.2 (unionCapSpecs rest)).trans ?_
    refine CapSpec.Equiv.union (CapSpec.Equiv.refl init) ?_
    exact ((ih (CapSpec.empty.union x.2)).trans
      (CapSpec.Equiv.union (CapSpec.empty_union x.2) (CapSpec.Equiv.refl _))).symm

theorem unionCapSpecs_cons (x : Import × CapSpec) (rest : List (Import × CapSpec)) :
    (unionCapSpecs (x :: rest)).Equiv (x.2.union (unionCapSpecs rest)) := by
  unfold unionCapSpecs
  simp only [List.foldl_cons]
  exact (unionCapSpecs_foldl (CapSpec.empty.union x.2) rest).trans
    (CapSpec.Equiv.union (CapSpec.empty_union x.2) (CapSpec.Equiv.refl _))

inductive CapListEquiv : List (Import × CapSpec) → List (Import × CapSpec) → Prop where
  | nil : CapListEquiv [] []
  | cons {imp : Import} {c₁ c₂ : CapSpec} {xs ys : List (Import × CapSpec)} :
      c₁.Equiv c₂ → CapListEquiv xs ys → CapListEquiv ((imp, c₁) :: xs) ((imp, c₂) :: ys)

theorem CapListEquiv.refl : ∀ xs : List (Import × CapSpec), CapListEquiv xs xs
  | [] => .nil
  | (_, c) :: rest => .cons (CapSpec.Equiv.refl c) (CapListEquiv.refl rest)

theorem CapListEquiv.symm {xs ys : List (Import × CapSpec)} (h : CapListEquiv xs ys) :
    CapListEquiv ys xs := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons hc.symm ih

theorem CapListEquiv.trans {xs ys zs : List (Import × CapSpec)}
    (h1 : CapListEquiv xs ys) (h2 : CapListEquiv ys zs) : CapListEquiv xs zs := by
  induction h1 generalizing zs with
  | nil => exact h2
  | cons hc _ ih =>
    cases h2 with
    | cons hc2 hrest2 => exact .cons (hc.trans hc2) (ih hrest2)

theorem CapListEquiv.unionCapSpecs {xs ys : List (Import × CapSpec)} (h : CapListEquiv xs ys) :
    (unionCapSpecs xs).Equiv (unionCapSpecs ys) := by
  induction h with
  | nil => exact CapSpec.Equiv.refl _
  | @cons imp c₁ c₂ xs ys hc _ ih =>
    exact (unionCapSpecs_cons (imp, c₁) xs).trans
      ((CapSpec.Equiv.union hc ih).trans (unionCapSpecs_cons (imp, c₂) ys).symm)

inductive GreedyDrops (base needs : CapSpec) :
    List (Import × CapSpec) → List (Import × CapSpec) →
    List Import → List (Import × CapSpec) → Prop where
  | nil {keptRev} :
      GreedyDrops base needs keptRev [] [] keptRev
  | drop {keptRev imp c rest dropped kept} :
      ((base.union (unionCapSpecs keptRev)).union (unionCapSpecs rest)).Covers needs →
      GreedyDrops base needs keptRev rest dropped kept →
      GreedyDrops base needs keptRev ((imp, c) :: rest) (imp :: dropped) kept
  | keep {keptRev imp c rest dropped kept} :
      ¬ ((base.union (unionCapSpecs keptRev)).union (unionCapSpecs rest)).Covers needs →
      GreedyDrops base needs ((imp, c) :: keptRev) rest dropped kept →
      GreedyDrops base needs keptRev ((imp, c) :: rest) dropped kept

theorem GreedyDrops.congr {b₁ b₂ n₁ n₂ : CapSpec}
    {k₁ k₂ r₁ r₂ kept₁ : List (Import × CapSpec)} {dropped : List Import}
    (hb : b₁.Equiv b₂) (hn : n₁.Equiv n₂) (hk : CapListEquiv k₁ k₂) (hr : CapListEquiv r₁ r₂)
    (h : GreedyDrops b₁ n₁ k₁ r₁ dropped kept₁) :
    ∃ kept₂, CapListEquiv kept₁ kept₂ ∧ GreedyDrops b₂ n₂ k₂ r₂ dropped kept₂ := by
  induction h generalizing k₂ r₂ with
  | nil =>
    cases hr
    exact ⟨k₂, hk, .nil⟩
  | drop hcov _ ih =>
    cases hr with
    | @cons _ _ _ _ ys hc hrest =>
      have hcov2 : ((b₂.union (unionCapSpecs k₂)).union (unionCapSpecs ys)).Covers n₂ :=
        (CapSpec.Equiv.covers_iff
          (CapSpec.Equiv.union (CapSpec.Equiv.union hb hk.unionCapSpecs) hrest.unionCapSpecs)
          hn).mp hcov
      obtain ⟨kept₂, hkeq, hgd⟩ := ih hk hrest
      exact ⟨kept₂, hkeq, .drop hcov2 hgd⟩
  | keep hncov _ ih =>
    cases hr with
    | @cons _ _ _ _ ys hc hrest =>
      have hncov2 : ¬ ((b₂.union (unionCapSpecs k₂)).union (unionCapSpecs ys)).Covers n₂ := by
        intro hcov2
        exact hncov ((CapSpec.Equiv.covers_iff
          (CapSpec.Equiv.union (CapSpec.Equiv.union hb hk.unionCapSpecs) hrest.unionCapSpecs)
          hn).mpr hcov2)
      obtain ⟨kept₂, hkeq, hgd⟩ := ih (.cons hc hk) hrest
      exact ⟨kept₂, hkeq, .keep hncov2 hgd⟩

theorem GreedyDrops.unique {b₁ b₂ n₁ n₂ : CapSpec}
    {k₁ k₂ r₁ r₂ kept₁ kept₂ : List (Import × CapSpec)} {d₁ d₂ : List Import}
    (hb : b₁.Equiv b₂) (hn : n₁.Equiv n₂) (hk : CapListEquiv k₁ k₂) (hr : CapListEquiv r₁ r₂)
    (h1 : GreedyDrops b₁ n₁ k₁ r₁ d₁ kept₁) (h2 : GreedyDrops b₂ n₂ k₂ r₂ d₂ kept₂) :
    d₁ = d₂ ∧ CapListEquiv kept₁ kept₂ := by
  induction h1 generalizing k₂ r₂ d₂ kept₂ with
  | nil =>
    cases hr
    cases h2
    exact ⟨rfl, hk⟩
  | drop hcov _ ih =>
    cases hr with
    | @cons _ _ _ _ ys hc hrest =>
      have hcov2 : ((b₂.union (unionCapSpecs k₂)).union (unionCapSpecs ys)).Covers n₂ :=
        (CapSpec.Equiv.covers_iff
          (CapSpec.Equiv.union (CapSpec.Equiv.union hb hk.unionCapSpecs) hrest.unionCapSpecs)
          hn).mp hcov
      cases h2 with
      | drop _ h2' =>
        obtain ⟨hd, hkeq⟩ := ih hk hrest h2'
        exact ⟨congrArg _ hd, hkeq⟩
      | keep hncov2 _ => exact absurd hcov2 hncov2
  | keep hncov _ ih =>
    cases hr with
    | @cons _ _ _ _ ys hc hrest =>
      have hncov2 : ¬ ((b₂.union (unionCapSpecs k₂)).union (unionCapSpecs ys)).Covers n₂ := by
        intro hcov2
        exact hncov ((CapSpec.Equiv.covers_iff
          (CapSpec.Equiv.union (CapSpec.Equiv.union hb hk.unionCapSpecs) hrest.unionCapSpecs)
          hn).mpr hcov2)
      cases h2 with
      | drop hcov2 _ => exact absurd hcov2 hncov2
      | keep _ h2' => exact ih (.cons hc hk) hrest h2'

theorem GreedyDrops.sound_aux {base needs : CapSpec}
    {keptRev rest kept : List (Import × CapSpec)} {dropped : List Import}
    (hcov : ((base.union (unionCapSpecs keptRev)).union (unionCapSpecs rest)).Covers needs)
    (hgd : GreedyDrops base needs keptRev rest dropped kept) :
    (base.union (unionCapSpecs kept)).Covers needs := by
  induction hgd with
  | nil =>
    exact (CapSpec.Equiv.covers_iff (CapSpec.union_empty _) (CapSpec.Equiv.refl needs)).mp hcov
  | drop hcan _ ih =>
    exact ih hcan
  | @keep keptRev imp c rest dropped kept _ _ ih =>
    apply ih
    have heq : ((base.union (unionCapSpecs ((imp, c) :: keptRev))).union (unionCapSpecs rest)).Equiv
        ((base.union (unionCapSpecs keptRev)).union (unionCapSpecs ((imp, c) :: rest))) := by
      refine (CapSpec.Equiv.union (CapSpec.Equiv.union (CapSpec.Equiv.refl base) (unionCapSpecs_cons (imp, c) keptRev))
        (CapSpec.Equiv.refl _)).trans ?_
      refine (CapSpec.Equiv.union (CapSpec.Equiv.union (CapSpec.Equiv.refl base) (CapSpec.union_comm c _))
        (CapSpec.Equiv.refl _)).trans ?_
      refine (CapSpec.Equiv.union (CapSpec.union_assoc base (unionCapSpecs keptRev) c).symm
        (CapSpec.Equiv.refl _)).trans ?_
      refine (CapSpec.union_assoc (base.union (unionCapSpecs keptRev)) c (unionCapSpecs rest)).trans ?_
      exact CapSpec.Equiv.union (CapSpec.Equiv.refl _) (unionCapSpecs_cons (imp, c) rest).symm
    exact (CapSpec.Equiv.covers_iff heq (CapSpec.Equiv.refl needs)).mpr hcov

theorem GreedyDrops.sound {base needs : CapSpec}
    {cands kept : List (Import × CapSpec)} {dropped : List Import}
    (hcov : (base.union (unionCapSpecs cands)).Covers needs)
    (hgd : GreedyDrops base needs [] cands dropped kept) :
    (base.union (unionCapSpecs kept)).Covers needs := by
  apply GreedyDrops.sound_aux _ hgd
  exact (CapSpec.Equiv.covers_iff
    (CapSpec.Equiv.union (CapSpec.union_empty base) (CapSpec.Equiv.refl _))
    (CapSpec.Equiv.refl needs)).mpr hcov

theorem GreedyDrops.dropped_mem {base needs : CapSpec}
    {keptRev rest kept : List (Import × CapSpec)} {dropped : List Import}
    (hgd : GreedyDrops base needs keptRev rest dropped kept) :
    ∀ imp ∈ dropped, imp ∈ rest.map (·.1) := by
  induction hgd with
  | nil => simp
  | drop _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih x hx')
  | keep _ _ ih =>
    intro x hx
    exact List.mem_cons_of_mem _ (ih x hx)

theorem GreedyDrops.partition_length {base needs : CapSpec}
    {keptRev rest kept : List (Import × CapSpec)} {dropped : List Import}
    (hgd : GreedyDrops base needs keptRev rest dropped kept) :
    dropped.length + kept.length = keptRev.length + rest.length := by
  induction hgd with
  | nil => simp
  | drop _ _ ih => simp [List.length_cons]; omega
  | keep _ _ ih => simp [List.length_cons] at ih ⊢; omega

def depConstNameSpec (env : Environment) (ref : Name) : Option Name :=
  if Lean.isReservedName env ref then none
  else match ref with
    | .str p s => if s.startsWith "_simp_" then some p else some ref
    | _ => some ref

def declIsMetaSpec (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  Lean.isMarkedMeta env inferFor || Lean.isDeclMeta env inferFor

def altOwnersSpec (env : Environment) (c : Name) : List Nat :=
  (List.range env.header.moduleData.size).flatMap fun i =>
    match env.header.moduleData[i]? with
    | none => []
    | some mod =>
      (mod.constNames.toList.filter fun cname =>
        cname == c && match env.constants.map₁.findConstModIdxCached? cname with
          | some j => j != i
          | none => false).map fun _ => i

def indirectUsesSpec (env : Environment) (c : Name) : List Nat :=
  (List.range env.header.moduleData.size).flatMap fun (i : Nat) =>
    ((Lean.getIndirectModUses env i).toList.filter fun e => e.declName == c).map fun _ => i

def FitsOwner (selfAvail : CapSpec) (needPub : Bool) (j : Nat) : Prop :=
  if needPub then selfAvail.dataPub j else selfAvail.dataPriv j

def FirstMatching (P : Nat → Prop) : List Nat → Option Nat → Prop
  | [], r => r = none
  | x :: xs, r => (P x ∧ r = some x) ∨ (¬ P x ∧ FirstMatching P xs r)

theorem FirstMatching.congr {P Q : Nat → Prop} (hPQ : ∀ x, P x ↔ Q x) :
    ∀ {l : List Nat} {r : Option Nat}, FirstMatching P l r ↔ FirstMatching Q l r
  | [], _ => Iff.rfl
  | x :: _, _ =>
    or_congr (and_congr (hPQ x) Iff.rfl)
      (and_congr (not_congr (hPQ x)) (FirstMatching.congr hPQ))

theorem FirstMatching.unique {P : Nat → Prop} :
    ∀ {l : List Nat} {r₁ r₂ : Option Nat}, FirstMatching P l r₁ → FirstMatching P l r₂ → r₁ = r₂
  | [], _, _, h1, h2 => h1.trans h2.symm
  | _ :: _, _, _, .inl ⟨_, h1⟩, .inl ⟨_, h2⟩ => h1.trans h2.symm
  | _ :: _, _, _, .inl ⟨hp, _⟩, .inr ⟨hnp, _⟩ => absurd hp hnp
  | _ :: _, _, _, .inr ⟨hnp, _⟩, .inl ⟨hp, _⟩ => absurd hp hnp
  | _ :: _, _, _, .inr ⟨_, h1⟩, .inr ⟨_, h2⟩ => FirstMatching.unique h1 h2

theorem firstMatching_of_find? (p : Nat → Bool) :
    ∀ (l : List Nat), FirstMatching (fun x => p x = true) l (l.find? p)
  | [] => rfl
  | x :: xs => by
    simp only [List.find?]
    cases hx : p x with
    | true => exact .inl ⟨hx, rfl⟩
    | false => exact .inr ⟨by simp [hx], firstMatching_of_find? p xs⟩

def ResolveOwnerSpec (selfAvail : CapSpec) (env : Environment) (c : Name) (primary : Nat)
    (needPub : Bool) (owner : Nat) : Prop :=
  (FitsOwner selfAvail needPub primary ∧ owner = primary) ∨
  (¬ FitsOwner selfAvail needPub primary ∧
    ((∃ j, FirstMatching (FitsOwner selfAvail needPub) (altOwnersSpec env c) (some j) ∧ owner = j) ∨
     (FirstMatching (FitsOwner selfAvail needPub) (altOwnersSpec env c) none ∧
       ((∃ j, FirstMatching selfAvail.dataPriv (altOwnersSpec env c) (some j) ∧ owner = j) ∨
        (FirstMatching selfAvail.dataPriv (altOwnersSpec env c) none ∧ owner = primary)))))

theorem FitsOwner.congr {s₁ s₂ : CapSpec} (hs : s₁.Equiv s₂) (needPub : Bool) (j : Nat) :
    FitsOwner s₁ needPub j ↔ FitsOwner s₂ needPub j := by
  cases needPub
  · exact hs.1 j
  · exact hs.2.1 j

theorem ResolveOwnerSpec.congr {s₁ s₂ : CapSpec} (hs : s₁.Equiv s₂)
    (env : Environment) (c : Name) (primary : Nat) (needPub : Bool) (owner : Nat) :
    ResolveOwnerSpec s₁ env c primary needPub owner ↔
      ResolveOwnerSpec s₂ env c primary needPub owner := by
  unfold ResolveOwnerSpec
  have hf := FitsOwner.congr hs needPub
  have hfm1 : ∀ r, FirstMatching (FitsOwner s₁ needPub) (altOwnersSpec env c) r ↔
      FirstMatching (FitsOwner s₂ needPub) (altOwnersSpec env c) r :=
    fun _ => FirstMatching.congr hf
  have hfm2 : ∀ r, FirstMatching s₁.dataPriv (altOwnersSpec env c) r ↔
      FirstMatching s₂.dataPriv (altOwnersSpec env c) r :=
    fun _ => FirstMatching.congr hs.1
  exact or_congr (and_congr (hf primary) Iff.rfl)
    (and_congr (not_congr (hf primary))
      (or_congr (exists_congr fun j => and_congr (hfm1 (some j)) Iff.rfl)
        (and_congr (hfm1 none)
          (or_congr (exists_congr fun j => and_congr (hfm2 (some j)) Iff.rfl)
            (and_congr (hfm2 none) Iff.rfl)))))

theorem ResolveOwnerSpec.unique {s : CapSpec} {env : Environment} {c : Name} {primary : Nat}
    {needPub : Bool} {o₁ o₂ : Nat}
    (h1 : ResolveOwnerSpec s env c primary needPub o₁)
    (h2 : ResolveOwnerSpec s env c primary needPub o₂) : o₁ = o₂ := by
  rcases h1 with ⟨hf1, rfl⟩ | ⟨hnf1, ⟨j1, hm1, rfl⟩ | ⟨hnone1, ⟨k1, hmk1, rfl⟩ | ⟨hknone1, rfl⟩⟩⟩
  · rcases h2 with ⟨_, rfl⟩ | ⟨hnf2, _⟩
    · rfl
    · exact absurd hf1 hnf2
  · rcases h2 with ⟨hf2, _⟩ | ⟨_, ⟨j2, hm2, rfl⟩ | ⟨hnone2, _⟩⟩
    · exact absurd hf2 hnf1
    · exact Option.some.inj (FirstMatching.unique hm1 hm2)
    · cases FirstMatching.unique hm1 hnone2
  · rcases h2 with ⟨hf2, _⟩ | ⟨_, ⟨j2, hm2, _⟩ | ⟨_, ⟨k2, hmk2, rfl⟩ | ⟨hknone2, _⟩⟩⟩
    · exact absurd hf2 hnf1
    · cases FirstMatching.unique hnone1 hm2
    · exact Option.some.inj (FirstMatching.unique hmk1 hmk2)
    · cases FirstMatching.unique hmk1 hknone2
  · rcases h2 with ⟨hf2, _⟩ | ⟨_, ⟨j2, hm2, _⟩ | ⟨_, ⟨k2, hmk2, _⟩ | ⟨_, rfl⟩⟩⟩
    · exact absurd hf2 hnf1
    · cases FirstMatching.unique hnone1 hm2
    · cases FirstMatching.unique hknone1 hmk2
    · rfl

def ExprConstNeed (env : Environment) (selfAvail : CapSpec) (modData : ModuleData)
    (selfIdx : Nat) (needPub checkIR declIsMeta : Bool) (c : Name)
    (j : Nat) (pub runtime comptime : Bool) : Prop :=
  ∃ dep primary,
    depConstNameSpec env c = some dep ∧
    dep ∉ modData.constNames.toList ∧
    env.constants.map₁.findConstModIdxCached? dep = some primary ∧
    primary ≠ selfIdx ∧
    ((ResolveOwnerSpec selfAvail env dep primary needPub j ∧
      pub = needPub ∧
      runtime = (checkIR && !declIsMeta && !declIsMetaSpec env dep) ∧
      comptime = (checkIR && declIsMeta && !declIsMetaSpec env dep)) ∨
     (j ∈ indirectUsesSpec env dep ∧
      runtime = false ∧ comptime = false ∧
      ((needPub = true ∧ selfAvail.dataPub j ∧ pub = true) ∨
       (¬ (needPub = true ∧ selfAvail.dataPub j) ∧ selfAvail.dataPriv j ∧ pub = false))))

def DeclNeeds (env : Environment) (selfAvail : CapSpec) (modData : ModuleData)
    (selfIdx : Nat) (ci : ConstantInfo) (j : Nat) (pub runtime comptime : Bool) : Prop :=
  let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
  let isPub := pubCI?.isSome
  let declMeta := declIsMetaSpec env ci.name
  (∃ c ∈ ci.type.getUsedConstants.toList,
    ExprConstNeed env selfAvail modData selfIdx isPub false declMeta c j pub runtime comptime) ∨
  (∃ e, ci.value? (allowOpaque := true) = some e ∧
    let valPub := if declMeta then isPub else pubCI?.any (·.hasValue (allowOpaque := true))
    let checkIR := match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false
    ∃ c ∈ e.getUsedConstants.toList,
      ExprConstNeed env selfAvail modData selfIdx valPub checkIR declMeta c j pub runtime comptime)

def RawModuleNeeds (env : Environment) (selfAvail : CapSpec) (modData : ModuleData)
    (selfIdx : Nat) : CapSpec where
  dataPriv j :=
    (∃ ci ∈ modData.constants.toList, ∃ p r c, DeclNeeds env selfAvail modData selfIdx ci j p r c) ∨
    (∃ u ∈ (Lean.getExtraModUses env selfIdx).toList, ∃ idx, env.getModuleIdx? u.module = some idx ∧ idx.toNat = j)
  dataPub j :=
    (∃ ci ∈ modData.constants.toList, ∃ r c, DeclNeeds env selfAvail modData selfIdx ci j true r c) ∨
    (∃ u ∈ (Lean.getExtraModUses env selfIdx).toList,
      u.isExported = true ∧ ∃ idx, env.getModuleIdx? u.module = some idx ∧ idx.toNat = j)
  irRuntime j :=
    ∃ ci ∈ modData.constants.toList, ∃ p c, DeclNeeds env selfAvail modData selfIdx ci j p true c
  irComptime j :=
    (∃ ci ∈ modData.constants.toList, ∃ p r, DeclNeeds env selfAvail modData selfIdx ci j p r true) ∨
    (∃ u ∈ (Lean.getExtraModUses env selfIdx).toList,
      u.isMeta = true ∧ ∃ idx, env.getModuleIdx? u.module = some idx ∧ idx.toNat = j)

theorem RawModuleNeeds.congr {env : Environment} {s₁ s₂ : CapSpec} (hs : s₁.Equiv s₂)
    (modData : ModuleData) (selfIdx : Nat) :
    (RawModuleNeeds env s₁ modData selfIdx).Equiv (RawModuleNeeds env s₂ modData selfIdx) := by
  have hecn : ∀ needPub checkIR declMeta c j p r cm,
      ExprConstNeed env s₁ modData selfIdx needPub checkIR declMeta c j p r cm ↔
      ExprConstNeed env s₂ modData selfIdx needPub checkIR declMeta c j p r cm := by
    intro needPub checkIR declMeta c j p r cm
    unfold ExprConstNeed
    exact exists_congr fun dep => exists_congr fun primary =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
        (or_congr
          (and_congr (ResolveOwnerSpec.congr hs env dep primary needPub j) Iff.rfl)
          (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
            (or_congr
              (and_congr Iff.rfl (and_congr (hs.2.1 j) Iff.rfl))
              (and_congr (not_congr (and_congr Iff.rfl (hs.2.1 j))) (and_congr (hs.1 j) Iff.rfl))))))))))
  have hdn : ∀ ci j p r cm,
      DeclNeeds env s₁ modData selfIdx ci j p r cm ↔
      DeclNeeds env s₂ modData selfIdx ci j p r cm := by
    intro ci j p r cm
    unfold DeclNeeds
    exact or_congr
      (exists_congr fun c => and_congr Iff.rfl (hecn _ _ _ c j p r cm))
      (exists_congr fun e => and_congr Iff.rfl
        (exists_congr fun c => and_congr Iff.rfl (hecn _ _ _ c j p r cm)))
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · exact or_congr (exists_congr fun ci => and_congr Iff.rfl
      (exists_congr fun p => exists_congr fun r => exists_congr fun cm => hdn ci j p r cm)) Iff.rfl
  · exact or_congr (exists_congr fun ci => and_congr Iff.rfl
      (exists_congr fun r => exists_congr fun cm => hdn ci j true r cm)) Iff.rfl
  · exact exists_congr fun ci => and_congr Iff.rfl
      (exists_congr fun p => exists_congr fun cm => hdn ci j p true cm)
  · exact or_congr (exists_congr fun ci => and_congr Iff.rfl
      (exists_congr fun p => exists_congr fun r => hdn ci j p r true)) Iff.rfl

def ModuleNeedsSpec (env : Environment) (trans : Nat → TransSpec) (i : Nat) (needs : CapSpec) : Prop :=
  ∃ modData, env.header.moduleData[i]? = some modData ∧
    (∀ u ∈ (Lean.getExtraModUses env i).toList, ∃ j, env.getModuleIdx? u.module = some j) ∧
    let selfAvail := (trans i).toCap
    needs.Equiv (CapSpec.addRevPreserve env selfAvail
      (selfAvail.clampPhases (RawModuleNeeds env selfAvail modData i)))

def unionTransList (env : Environment) (trans : Nat → TransSpec) : List Import → TransSpec
  | [] => TransSpec.empty
  | imp :: rest =>
    match env.getModuleIdx? imp.module with
    | none => unionTransList env trans rest
    | some j => (TransSpec.importContrib imp j.toNat (trans j.toNat)).union (unionTransList env trans rest)

def EnvImportsWellFormed (env : Environment) (trans : Nat → TransSpec) : Prop :=
  ∀ i < env.header.moduleData.size,
    ∃ mod, env.header.moduleData[i]? = some mod ∧
      (∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j ∧ j.toNat < i) ∧
      (trans i).Equiv (unionTransList env trans mod.imports.toList)

theorem unionTransList_congr {env : Environment} {t₁ t₂ : Nat → TransSpec} {imps : List Import}
    (h : ∀ imp ∈ imps, ∀ j, env.getModuleIdx? imp.module = some j → (t₁ j.toNat).Equiv (t₂ j.toNat)) :
    (unionTransList env t₁ imps).Equiv (unionTransList env t₂ imps) := by
  induction imps with
  | nil => exact TransSpec.Equiv.refl _
  | cons imp rest ih =>
    unfold unionTransList
    cases hj : env.getModuleIdx? imp.module with
    | none => exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    | some j =>
      exact TransSpec.Equiv.union
        (TransSpec.Equiv.importContrib imp j.toNat (h imp List.mem_cons_self j hj))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem envImportsWellFormed_unique {env : Environment} {t₁ t₂ : Nat → TransSpec}
    (h1 : EnvImportsWellFormed env t₁) (h2 : EnvImportsWellFormed env t₂) :
    ∀ i < env.header.moduleData.size, (t₁ i).Equiv (t₂ i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨mod1, hmd1, himps1, heq1⟩ := h1 i hi
    obtain ⟨mod2, hmd2, _, heq2⟩ := h2 i hi
    rw [hmd1] at hmd2
    cases hmd2
    refine heq1.trans ((unionTransList_congr fun imp himp j hj => ?_).trans heq2.symm)
    obtain ⟨j', hj', hlt⟩ := himps1 imp himp
    rw [hj] at hj'
    cases hj'
    exact ih j.toNat hlt (Nat.lt_trans hlt hi)

inductive ImportCandidatesSpec (env : Environment) (trans : Nat → TransSpec) :
    List Import → CapSpec → List (Nat × Import × CapSpec) → Prop where
  | nil : ImportCandidatesSpec env trans [] CapSpec.empty []
  | keptBase {imp rest base cands j} :
      env.getModuleIdx? imp.module = some j →
      j.toNat < env.header.moduleData.size →
      (imp.module = `Init ∨ imp.importAll = true) →
      ImportCandidatesSpec env trans rest base cands →
      ImportCandidatesSpec env trans (imp :: rest)
        (base.union (TransSpec.importContrib imp j.toNat (trans j.toNat)).toCap) cands
  | candidate {imp rest base cands j} :
      env.getModuleIdx? imp.module = some j →
      j.toNat < env.header.moduleData.size →
      imp.module ≠ `Init →
      imp.importAll = false →
      ImportCandidatesSpec env trans rest base cands →
      ImportCandidatesSpec env trans (imp :: rest) base
        ((j.toNat, imp, (TransSpec.importContrib imp j.toNat (trans j.toNat)).toCap) :: cands)

def sortCandSpecs (cands : List (Nat × Import × CapSpec)) : List (Import × CapSpec) :=
  (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)

inductive CandSpecListEquiv : List (Nat × Import × CapSpec) → List (Nat × Import × CapSpec) → Prop where
  | nil : CandSpecListEquiv [] []
  | cons {j : Nat} {imp : Import} {c₁ c₂ : CapSpec} {xs ys : List (Nat × Import × CapSpec)} :
      c₁.Equiv c₂ → CandSpecListEquiv xs ys →
      CandSpecListEquiv ((j, imp, c₁) :: xs) ((j, imp, c₂) :: ys)

theorem CandSpecListEquiv.symm {xs ys : List (Nat × Import × CapSpec)} (h : CandSpecListEquiv xs ys) :
    CandSpecListEquiv ys xs := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons hc.symm ih

theorem CandSpecListEquiv.exists_zipped {xs ys : List (Nat × Import × CapSpec)}
    (h : CandSpecListEquiv xs ys) :
    ∃ ps : List (Nat × Import × CapSpec × CapSpec),
      xs = ps.map (fun p => (p.1, p.2.1, p.2.2.1)) ∧
      ys = ps.map (fun p => (p.1, p.2.1, p.2.2.2)) ∧
      ∀ p ∈ ps, p.2.2.1.Equiv p.2.2.2 := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons j imp c₁ c₂ _ _ hc _ ih =>
    obtain ⟨ps, hxs, hys, hall⟩ := ih
    refine ⟨(j, imp, c₁, c₂) :: ps, by simp [hxs], by simp [hys], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hc
    · exact hall p hp'

theorem CandSpecListEquiv.of_zipped (ps : List (Nat × Import × CapSpec × CapSpec))
    (hall : ∀ p ∈ ps, p.2.2.1.Equiv p.2.2.2) :
    CandSpecListEquiv
      (ps.map fun p => (p.1, p.2.1, p.2.2.1))
      (ps.map fun p => (p.1, p.2.1, p.2.2.2)) := by
  induction ps with
  | nil => exact .nil
  | cons p rest ih =>
    exact .cons (hall p List.mem_cons_self) (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))

theorem CandSpecListEquiv.map_tail {xs ys : List (Nat × Import × CapSpec)}
    (h : CandSpecListEquiv xs ys) :
    CapListEquiv (xs.map fun p => (p.2.1, p.2.2)) (ys.map fun p => (p.2.1, p.2.2)) := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons hc ih

theorem CandSpecListEquiv.mergeSort {xs ys : List (Nat × Import × CapSpec)}
    (h : CandSpecListEquiv xs ys) :
    CandSpecListEquiv
      (xs.mergeSort fun a b => b.1 ≤ a.1)
      (ys.mergeSort fun a b => b.1 ≤ a.1) := by
  obtain ⟨ps, rfl, rfl, hall⟩ := h.exists_zipped
  have h1 : (ps.map fun p => (p.1, p.2.1, p.2.2.1)).mergeSort (fun a b => b.1 ≤ a.1) =
      (ps.mergeSort fun a b => b.1 ≤ a.1).map (fun p => (p.1, p.2.1, p.2.2.1)) :=
    (List.map_mergeSort (l := ps) (f := fun (p : Nat × Import × CapSpec × CapSpec) => (p.1, p.2.1, p.2.2.1))
      (r := fun a b => b.1 ≤ a.1) (s := fun a b => b.1 ≤ a.1) (fun _ _ _ _ => rfl)).symm
  have h2 : (ps.map fun p => (p.1, p.2.1, p.2.2.2)).mergeSort (fun a b => b.1 ≤ a.1) =
      (ps.mergeSort fun a b => b.1 ≤ a.1).map (fun p => (p.1, p.2.1, p.2.2.2)) :=
    (List.map_mergeSort (l := ps) (f := fun (p : Nat × Import × CapSpec × CapSpec) => (p.1, p.2.1, p.2.2.2))
      (r := fun a b => b.1 ≤ a.1) (s := fun a b => b.1 ≤ a.1) (fun _ _ _ _ => rfl)).symm
  rw [h1, h2]
  exact CandSpecListEquiv.of_zipped _ fun p hp =>
    hall p ((List.mergeSort_perm ps (fun a b => b.1 ≤ a.1)).subset hp)

theorem CandSpecListEquiv.sortCandSpecs {xs ys : List (Nat × Import × CapSpec)}
    (h : CandSpecListEquiv xs ys) :
    CapListEquiv (UnusedImports.sortCandSpecs xs) (UnusedImports.sortCandSpecs ys) :=
  h.mergeSort.map_tail

theorem ImportCandidatesSpec.unique {env : Environment} {t₁ t₂ : Nat → TransSpec}
    (ht : ∀ i < env.header.moduleData.size, (t₁ i).Equiv (t₂ i))
    {imps : List Import} {b₁ b₂ : CapSpec} {c₁ c₂ : List (Nat × Import × CapSpec)}
    (h1 : ImportCandidatesSpec env t₁ imps b₁ c₁)
    (h2 : ImportCandidatesSpec env t₂ imps b₂ c₂) :
    b₁.Equiv b₂ ∧ CandSpecListEquiv c₁ c₂ := by
  induction h1 generalizing b₂ c₂ with
  | nil =>
    cases h2
    exact ⟨CapSpec.Equiv.refl _, .nil⟩
  | keptBase hj hlt hor _ ih =>
    cases h2 with
    | keptBase hj2 _ _ h2' =>
      rw [hj] at hj2; cases hj2
      obtain ⟨hb, hc⟩ := ih h2'
      exact ⟨CapSpec.Equiv.union hb (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (ht _ hlt))), hc⟩
    | candidate _ _ hni hna _ =>
      rcases hor with hinit | hia
      · exact absurd hinit hni
      · rw [hna] at hia; cases hia
  | candidate hj hlt hni hna _ ih =>
    cases h2 with
    | keptBase _ _ hor _ =>
      rcases hor with hinit | hia
      · exact absurd hinit hni
      · rw [hna] at hia; cases hia
    | candidate hj2 _ _ _ h2' =>
      rw [hj] at hj2; cases hj2
      obtain ⟨hb, hc⟩ := ih h2'
      exact ⟨hb, .cons (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (ht _ hlt))) hc⟩

def ModuleIsModuleFile (env : Environment) (m : Name) : Prop :=
  ∃ (k : Nat) (data : ModuleData), env.header.moduleNames[k]? = some m ∧
    env.header.moduleData[k]? = some data ∧ data.isModule = true

def EnvUnusedCleanSpec (env : Environment) (Claimed : Name → Prop)
    (allow : List Regula.Closed.AllowEntry) : Prop :=
  ∃ trans : Nat → TransSpec,
    EnvImportsWellFormed env trans ∧
    (∀ i < env.header.moduleData.size,
      ∃ modName modData,
        env.header.moduleNames[i]? = some modName ∧
        env.header.moduleData[i]? = some modData ∧
        (Claimed modName → modData.isModule = true →
          ∃ needs baseAvail cands dropped kept,
            ModuleNeedsSpec env trans i needs ∧
            ImportCandidatesSpec env trans modData.imports.toList baseAvail cands ∧
            (baseAvail.union (unionCapSpecs (sortCandSpecs cands))).Covers needs ∧
            GreedyDrops baseAvail needs [] (sortCandSpecs cands) dropped kept)) ∧
    ∀ m imp,
      (Claimed m ∧ ModuleIsModuleFile env m ∧
        ∃ i modData needs baseAvail cands dropped kept u,
          i < env.header.moduleData.size ∧
          env.header.moduleNames[i]? = some m ∧
          env.header.moduleData[i]? = some modData ∧
          modData.isModule = true ∧
          ModuleNeedsSpec env trans i needs ∧
          ImportCandidatesSpec env trans modData.imports.toList baseAvail cands ∧
          GreedyDrops baseAvail needs [] (sortCandSpecs cands) dropped kept ∧
          u ∈ dropped ∧ u.module = imp) ↔
      (∃ a ∈ allow, a.rule = .rg3010 ∧ a.module = m ∧ a.imported = imp)

theorem envUnusedCleanSpec_congr {env : Environment} {C₁ C₂ : Name → Prop}
    (hC : ∀ m, C₁ m ↔ C₂ m) (allow : List Regula.Closed.AllowEntry) :
    EnvUnusedCleanSpec env C₁ allow ↔ EnvUnusedCleanSpec env C₂ allow := by
  unfold EnvUnusedCleanSpec
  exact exists_congr fun trans =>
    and_congr Iff.rfl
      (and_congr
        (forall_congr' fun i => imp_congr Iff.rfl
          (exists_congr fun modName => exists_congr fun modData =>
            and_congr Iff.rfl (and_congr Iff.rfl (imp_congr (hC modName) Iff.rfl))))
        (forall_congr' fun m => forall_congr' fun imp =>
          iff_congr (and_congr (hC m) Iff.rfl) Iff.rfl))

def needsToSpec (n : Needs) : CapSpec where
  dataPriv j := n.dataPriv.has j = true
  dataPub j := n.dataPub.has j = true
  irRuntime j := n.irRuntime.has j = true
  irComptime j := n.irComptime.has j = true

def transImpsToSpec (t : TransImps) : TransSpec where
  pub j := t.pub.has j = true
  priv j := t.priv.has j = true
  metaPub j := t.metaPub.has j = true
  metaPriv j := t.metaPriv.has j = true

theorem bitset_has_empty (i : Nat) : Bitset.empty.has i = false :=
  Nat.zero_testBit i

theorem bitset_has_singleton (j i : Nat) : (Bitset.singleton j).has i = (i == j) := by
  unfold Bitset.singleton Bitset.has
  rw [Nat.testBit_shiftLeft]
  by_cases h : j ≤ i
  · have hge : decide (j ≤ i) = true := decide_eq_true h
    simp only [hge, Bool.true_and]
    cases hd : i - j with
    | zero =>
      have hij : i = j := by omega
      subst hij
      simp
    | succ k =>
      have hne : i ≠ j := by omega
      have h1 : (1 : Nat).testBit (k + 1) = false := by
        cases h0 : (1 : Nat).testBit (k + 1)
        · rfl
        · simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h0
      rw [h1, beq_false_of_ne hne]
  · have hge : decide (j ≤ i) = false := decide_eq_false h
    have hne : i ≠ j := by omega
    simp [hge, hne]

theorem bitset_has_union (a b : Bitset) (i : Nat) :
    (a.union b).has i = (a.has i || b.has i) := by
  unfold Bitset.union Bitset.has
  exact Nat.testBit_or a.toNat b.toNat i

theorem bitset_has_inter (a b : Bitset) (i : Nat) :
    (a.inter b).has i = (a.has i && b.has i) := by
  unfold Bitset.inter Bitset.has
  exact Nat.testBit_and a.toNat b.toNat i

theorem bitset_eq_of_has {a b : Bitset} (h : ∀ i, a.has i = b.has i) : a = b := by
  cases a; cases b
  exact congrArg Bitset.mk (Nat.eq_of_testBit_eq h)

theorem bitset_subset_iff (a b : Bitset) :
    a.subset b = true ↔ ∀ i, a.has i = true → b.has i = true := by
  unfold Bitset.subset
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have htb : (a.toNat ^^^ (a.toNat &&& b.toNat)).testBit i = (0 : Nat).testBit i :=
      congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at htb
    change a.toNat.testBit i = true at hi
    rw [hi, Bool.true_and] at htb
    cases hb : b.toNat.testBit i
    · simp [hb] at htb
    · exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.toNat.testBit i
    · simp
    · have hb : b.toNat.testBit i = true := h i ha
      simp [hb]

theorem needs_covers_iff (avail req : Needs) :
    avail.covers req = true ↔ (needsToSpec avail).Covers (needsToSpec req) := by
  unfold Needs.covers CapSpec.Covers needsToSpec
  simp only [Bool.and_eq_true, bitset_subset_iff, and_assoc]

theorem needs_eq_of_equiv {a b : Needs} (h : (needsToSpec a).Equiv (needsToSpec b)) : a = b := by
  cases a; cases b
  congr 1 <;> apply bitset_eq_of_has <;> intro i <;> rw [Bool.eq_iff_iff]
  · exact h.1 i
  · exact h.2.1 i
  · exact h.2.2.1 i
  · exact h.2.2.2 i

theorem transImps_eq_of_equiv {a b : TransImps} (h : (transImpsToSpec a).Equiv (transImpsToSpec b)) : a = b := by
  cases a; cases b
  congr 1 <;> apply bitset_eq_of_has <;> intro i <;> rw [Bool.eq_iff_iff]
  · exact h.1 i
  · exact h.2.1 i
  · exact h.2.2.1 i
  · exact h.2.2.2 i

theorem needs_toSpec_empty : (needsToSpec ({} : Needs)).Equiv CapSpec.empty := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [needsToSpec, CapSpec.empty, bitset_has_empty]

theorem needs_toSpec_unionAll (a b : Needs) :
    (needsToSpec (a.unionAll b)).Equiv ((needsToSpec a).union (needsToSpec b)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [Needs.unionAll, needsToSpec, CapSpec.union, bitset_has_union]

theorem needs_unionAll_assoc (a b c : Needs) :
    (a.unionAll b).unionAll c = a.unionAll (b.unionAll c) :=
  needs_eq_of_equiv <|
    ((needs_toSpec_unionAll _ _).trans (CapSpec.Equiv.union (needs_toSpec_unionAll _ _) (CapSpec.Equiv.refl _))).trans <|
    (CapSpec.union_assoc _ _ _).trans <|
    ((CapSpec.Equiv.union (CapSpec.Equiv.refl _) (needs_toSpec_unionAll _ _).symm).trans
      (needs_toSpec_unionAll _ _).symm)

theorem needs_unionAll_comm (a b : Needs) : a.unionAll b = b.unionAll a :=
  needs_eq_of_equiv <|
    (needs_toSpec_unionAll a b).trans ((CapSpec.union_comm _ _).trans (needs_toSpec_unionAll b a).symm)

theorem needs_empty_unionAll (a : Needs) : ({} : Needs).unionAll a = a :=
  needs_eq_of_equiv <|
    (needs_toSpec_unionAll {} a).trans
      ((CapSpec.Equiv.union needs_toSpec_empty (CapSpec.Equiv.refl _)).trans (CapSpec.empty_union _))

theorem needs_unionAll_empty (a : Needs) : a.unionAll {} = a := by
  rw [needs_unionAll_comm, needs_empty_unionAll]

theorem needs_toSpec_addNeed (n : Needs) (j : Nat) (p r c : Bool) :
    (needsToSpec (n.addNeed j p r c)).Equiv ((needsToSpec n).addNeed j p r c) := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · simp [Needs.addNeed, needsToSpec, CapSpec.addNeed, bitset_has_union, bitset_has_singleton]
  · cases p <;> simp [Needs.addNeed, needsToSpec, CapSpec.addNeed, bitset_has_union, bitset_has_singleton]
  · cases r <;> simp [Needs.addNeed, needsToSpec, CapSpec.addNeed, bitset_has_union, bitset_has_singleton]
  · cases c <;> simp [Needs.addNeed, needsToSpec, CapSpec.addNeed, bitset_has_union, bitset_has_singleton]

theorem needs_toSpec_clampPhases (s r : Needs) :
    (needsToSpec (s.clampPhases r)).Equiv ((needsToSpec s).clampPhases (needsToSpec r)) := by
  refine ⟨fun k => Iff.rfl, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
    simp [Needs.clampPhases, needsToSpec, CapSpec.clampPhases, bitset_has_inter]

theorem needs_clampPhases_covers_iff (selfAvail raw : Needs) :
    selfAvail.covers (selfAvail.clampPhases raw) = true ↔
      ∀ j, raw.dataPriv.has j = true → selfAvail.dataPriv.has j = true := by
  rw [needs_covers_iff]
  exact (CapSpec.Equiv.covers_iff (CapSpec.Equiv.refl _) (needs_toSpec_clampPhases selfAvail raw)).trans
    (CapSpec.clampPhases_covers_iff (needsToSpec selfAvail) (needsToSpec raw))

theorem transImps_toSpec_empty : (transImpsToSpec ({} : TransImps)).Equiv TransSpec.empty := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [transImpsToSpec, TransSpec.empty, bitset_has_empty]

theorem transImps_toSpec_unionAll (a b : TransImps) :
    (transImpsToSpec (a.unionAll b)).Equiv ((transImpsToSpec a).union (transImpsToSpec b)) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [TransImps.unionAll, transImpsToSpec, TransSpec.union, bitset_has_union]

theorem transImps_toNeeds_toSpec (t : TransImps) :
    (needsToSpec t.toNeeds).Equiv (transImpsToSpec t).toCap := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [TransImps.toNeeds, needsToSpec, transImpsToSpec, TransSpec.toCap, bitset_has_union]

theorem transImps_toNeeds_unionAll (a b : TransImps) :
    (a.unionAll b).toNeeds = a.toNeeds.unionAll b.toNeeds :=
  needs_eq_of_equiv <|
    (transImps_toNeeds_toSpec (a.unionAll b)).trans <|
    (TransSpec.Equiv.toCap (transImps_toSpec_unionAll a b)).trans <|
    (TransSpec.toCap_union (transImpsToSpec a) (transImpsToSpec b)).trans <|
    (CapSpec.Equiv.union (transImps_toNeeds_toSpec a).symm (transImps_toNeeds_toSpec b).symm).trans
      (needs_toSpec_unionAll a.toNeeds b.toNeeds).symm

theorem importTransContrib_toSpec (imp : Import) (j : Nat) (dep : TransImps) :
    (transImpsToSpec (importTransContrib imp j dep)).Equiv (TransSpec.importContrib imp j (transImpsToSpec dep)) := by
  rcases imp with ⟨mod, all, exp, meta_⟩
  cases exp <;> cases meta_ <;> cases all <;>
    (refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;>
      simp [importTransContrib, transImpsToSpec, TransSpec.importContrib,
        bitset_has_empty, bitset_has_union, bitset_has_singleton] <;> grind only)

theorem addTransitiveImps_toSpec (t : TransImps) (imp : Import) (j : Nat) (dep : TransImps) :
    (transImpsToSpec (addTransitiveImps t imp j dep)).Equiv
      ((transImpsToSpec t).union (TransSpec.importContrib imp j (transImpsToSpec dep))) :=
  (transImps_toSpec_unionAll t _).trans
    (TransSpec.Equiv.union (TransSpec.Equiv.refl _) (importTransContrib_toSpec imp j dep))

theorem unionContribs_foldl (init : Needs) (xs : List (Import × Needs)) :
    xs.foldl (fun acc p => acc.unionAll p.2) init = init.unionAll (unionContribs xs) := by
  induction xs generalizing init with
  | nil =>
    show init = init.unionAll {}
    rw [needs_unionAll_empty]
  | cons x rest ih =>
    unfold unionContribs
    simp only [List.foldl_cons]
    rw [ih, ih, needs_empty_unionAll, needs_unionAll_assoc]

theorem unionContribs_cons (x : Import × Needs) (rest : List (Import × Needs)) :
    unionContribs (x :: rest) = x.2.unionAll (unionContribs rest) := by
  unfold unionContribs
  simp only [List.foldl_cons, needs_empty_unionAll]
  exact unionContribs_foldl x.2 rest

theorem unionContribs_append (xs ys : List (Import × Needs)) :
    unionContribs (xs ++ ys) = (unionContribs xs).unionAll (unionContribs ys) := by
  induction xs with
  | nil => simp [unionContribs, needs_empty_unionAll]
  | cons x rest ih =>
    rw [List.cons_append, unionContribs_cons, unionContribs_cons, ih, needs_unionAll_assoc]

theorem unionContribs_perm {xs ys : List (Import × Needs)} (h : xs.Perm ys) :
    unionContribs xs = unionContribs ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [unionContribs_cons, unionContribs_cons, ih]
  | swap x y rest =>
    rw [unionContribs_cons, unionContribs_cons, unionContribs_cons, unionContribs_cons,
      ← needs_unionAll_assoc, needs_unionAll_comm y.2 x.2, needs_unionAll_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem unionContribs_toSpec (xs : List (Import × Needs)) :
    (needsToSpec (unionContribs xs)).Equiv (unionCapSpecs (xs.map fun p => (p.1, needsToSpec p.2))) := by
  induction xs with
  | nil => exact needs_toSpec_empty
  | cons x rest ih =>
    rw [unionContribs_cons, List.map_cons]
    exact (needs_toSpec_unionAll x.2 _).trans
      ((CapSpec.Equiv.union (CapSpec.Equiv.refl _) ih).trans
        (unionCapSpecs_cons (x.1, needsToSpec x.2) (rest.map fun p => (p.1, needsToSpec p.2))).symm)

def suffixSpec : List (Import × Needs) → List (Import × Needs × Needs)
  | [] => []
  | (imp, c) :: rest => (imp, c, unionContribs rest) :: suffixSpec rest

theorem suffixUnionsGo_eq (acc : Needs) (out : List (Import × Needs × Needs))
    (rev : List (Import × Needs)) (tail : List (Import × Needs))
    (hacc : acc = unionContribs tail) (hout : out = suffixSpec tail) :
    suffixUnionsGo acc out rev = suffixSpec (rev.reverse ++ tail) := by
  induction rev generalizing acc out tail with
  | nil => simpa [suffixUnionsGo] using hout
  | cons p rest ih =>
    rcases p with ⟨imp, c⟩
    simp only [suffixUnionsGo, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (c.unionAll acc) ((imp, c, acc) :: out) ((imp, c) :: tail)
      (by rw [hacc, unionContribs_cons])
      (by simp [suffixSpec, hacc, hout])

theorem withSuffixUnions_eq_suffixSpec (cands : List (Import × Needs)) :
    withSuffixUnions cands = suffixSpec cands := by
  unfold withSuffixUnions
  have h := suffixUnionsGo_eq {} [] cands.reverse [] rfl rfl
  simpa using h

theorem withSuffixUnions_head_union (cands : List (Import × Needs)) :
    (match withSuffixUnions cands with
      | [] => {}
      | (_, c, after) :: _ => c.unionAll after) = unionContribs cands := by
  rw [withSuffixUnions_eq_suffixSpec]
  cases cands with
  | nil => rfl
  | cons p rest =>
    rcases p with ⟨imp, c⟩
    simp [suffixSpec, unionContribs_cons]

theorem greedyRedundantLoop_spec (base needs : Needs) :
    ∀ (rest keptRev : List (Import × Needs)) (droppedRev : List Import),
      let (dropped, kept) :=
        greedyRedundantLoop needs (base.unionAll (unionContribs keptRev)) droppedRev keptRev (suffixSpec rest)
      ∃ droppedTail,
        dropped = droppedRev.reverse ++ droppedTail ∧
        GreedyDrops (needsToSpec base) (needsToSpec needs)
          (keptRev.map fun p => (p.1, needsToSpec p.2))
          (rest.map fun p => (p.1, needsToSpec p.2))
          droppedTail
          (kept.map fun p => (p.1, needsToSpec p.2))
  | [], keptRev, droppedRev => by
    simp only [suffixSpec, greedyRedundantLoop, List.map_nil]
    exact ⟨[], by simp, .nil⟩
  | (imp, c) :: rest, keptRev, droppedRev => by
    simp only [suffixSpec, greedyRedundantLoop, List.map_cons]
    have hcovIff :
        ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)).covers needs = true ↔
        (((needsToSpec base).union (unionCapSpecs (keptRev.map fun p => (p.1, needsToSpec p.2)))).union
          (unionCapSpecs (rest.map fun p => (p.1, needsToSpec p.2)))).Covers (needsToSpec needs) := by
      rw [needs_covers_iff]
      refine CapSpec.Equiv.covers_iff ?_ (CapSpec.Equiv.refl _)
      exact (needs_toSpec_unionAll _ _).trans
        (CapSpec.Equiv.union
          ((needs_toSpec_unionAll _ _).trans (CapSpec.Equiv.union (CapSpec.Equiv.refl _) (unionContribs_toSpec keptRev)))
          (unionContribs_toSpec rest))
    by_cases hcan : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)).covers needs = true
    · simp only [hcan, ↓reduceIte]
      have hih := greedyRedundantLoop_spec base needs rest keptRev (imp :: droppedRev)
      dsimp only at hih ⊢
      obtain ⟨dt, hdrop, hgd⟩ := hih
      refine ⟨imp :: dt, ?_, .drop (hcovIff.mp hcan) hgd⟩
      simpa [List.reverse_cons, List.append_assoc] using hdrop
    · have hfalse : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)).covers needs = false := by
        cases h0 : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)).covers needs
        · rfl
        · exact absurd h0 hcan
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hacc : (base.unionAll (unionContribs keptRev)).unionAll c =
          base.unionAll (unionContribs ((imp, c) :: keptRev)) := by
        rw [unionContribs_cons, needs_unionAll_comm c (unionContribs keptRev), ← needs_unionAll_assoc]
      rw [hacc]
      have hih := greedyRedundantLoop_spec base needs rest ((imp, c) :: keptRev) droppedRev
      dsimp only at hih ⊢
      obtain ⟨dt, hdrop, hgd⟩ := hih
      exact ⟨dt, hdrop, .keep (fun hc => hcan (hcovIff.mpr hc)) hgd⟩

theorem greedyRedundantSplit_spec (base needs : Needs) (cands : List (Import × Needs)) :
    let (dropped, kept) := greedyRedundantSplit base needs cands
    GreedyDrops (needsToSpec base) (needsToSpec needs) []
      (cands.map fun p => (p.1, needsToSpec p.2))
      dropped
      (kept.map fun p => (p.1, needsToSpec p.2)) := by
  unfold greedyRedundantSplit
  rw [withSuffixUnions_eq_suffixSpec]
  have h := greedyRedundantLoop_spec base needs cands [] []
  have hbase : base.unionAll (unionContribs []) = base := needs_unionAll_empty base
  rw [hbase] at h
  simpa using h

theorem greedyRedundant_sound (base needs : Needs) (cands : List (Import × Needs))
    (hcov : (base.unionAll (unionContribs cands)).covers needs = true) :
    (base.unionAll (unionContribs (greedyRedundantSplit base needs cands).2)).covers needs = true := by
  have hgd := greedyRedundantSplit_spec base needs cands
  have hcovSpec : ((needsToSpec base).union (unionCapSpecs (cands.map fun p => (p.1, needsToSpec p.2)))).Covers (needsToSpec needs) :=
    (CapSpec.Equiv.covers_iff
      ((needs_toSpec_unionAll _ _).trans (CapSpec.Equiv.union (CapSpec.Equiv.refl _) (unionContribs_toSpec cands)))
      (CapSpec.Equiv.refl _)).mp ((needs_covers_iff _ _).mp hcov)
  have hkept := GreedyDrops.sound hcovSpec hgd
  rw [needs_covers_iff]
  exact (CapSpec.Equiv.covers_iff
    ((needs_toSpec_unionAll _ _).trans (CapSpec.Equiv.union (CapSpec.Equiv.refl _) (unionContribs_toSpec _)))
    (CapSpec.Equiv.refl _)).mpr hkept

theorem greedyRedundant_dropped_mem (base needs : Needs) (cands : List (Import × Needs)) :
    ∀ imp ∈ greedyRedundant base needs cands, imp ∈ cands.map (·.1) := by
  intro imp himp
  have h := GreedyDrops.dropped_mem (greedyRedundantSplit_spec base needs cands) imp himp
  simpa [List.map_map, Function.comp_def] using h

theorem greedyRedundant_partition_length (base needs : Needs) (cands : List (Import × Needs)) :
    (greedyRedundantSplit base needs cands).1.length +
      (greedyRedundantSplit base needs cands).2.length = cands.length := by
  have h := GreedyDrops.partition_length (greedyRedundantSplit_spec base needs cands)
  simpa [greedyRedundantSplit] using h

def ReservedCacheValid (env : Environment) (cache : Std.HashMap Name Bool) : Prop :=
  ∀ n b, cache.get? n = some b → b = Lean.isReservedName env n

theorem reservedCacheValid_empty (env : Environment) : ReservedCacheValid env {} := by
  intro n b h
  simp [Std.HashMap.get?_eq_getElem?] at h

theorem isReservedNameCached_spec (env : Environment) (cache : Std.HashMap Name Bool) (ref : Name)
    (hvalid : ReservedCacheValid env cache) :
    (isReservedNameCached env cache ref).1 = Lean.isReservedName env ref ∧
    ReservedCacheValid env (isReservedNameCached env cache ref).2 := by
  unfold isReservedNameCached
  cases hg : cache.get? ref with
  | some b =>
    exact ⟨hvalid ref b hg, hvalid⟩
  | none =>
    refine ⟨rfl, fun n v hn => ?_⟩
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hn
    split at hn
    · rename_i heq
      cases hn
      have hnr : ref = n := beq_iff_eq.mp heq
      rw [hnr]
    · exact hvalid n v (by simpa [Std.HashMap.get?_eq_getElem?] using hn)

theorem getDepConstName?_spec (env : Environment) (cache : Std.HashMap Name Bool) (ref : Name)
    (hvalid : ReservedCacheValid env cache) :
    (getDepConstName? env cache ref).1 = depConstNameSpec env ref ∧
    ReservedCacheValid env (getDepConstName? env cache ref).2 := by
  obtain ⟨hb, hv⟩ := isReservedNameCached_spec env cache ref hvalid
  unfold getDepConstName? depConstNameSpec
  rcases hres : isReservedNameCached env cache ref with ⟨isRes, cache'⟩
  rw [hres] at hb hv
  dsimp only at hb hv ⊢
  rw [hb]
  cases Lean.isReservedName env ref with
  | true => exact ⟨rfl, hv⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ref with
    | anonymous => exact ⟨rfl, hv⟩
    | num _ _ => exact ⟨rfl, hv⟩
    | str p s =>
      by_cases hs : s.startsWith "_simp_" = true
      · simp [hs]; exact hv
      · simp [hs]; exact hv

theorem isDeclMeta'_eq_spec (env : Environment) (declName : Name) :
    isDeclMeta' env declName = declIsMetaSpec env declName := by
  unfold isDeclMeta' declIsMetaSpec
  rfl

theorem addAltOwners_spec (env : Environment) (i : Nat)
    (init : Std.HashMap Name (Array Nat)) (names : List Name) (c : Name) :
    ((names.foldl (init := init) fun acc cname =>
        match env.constants.map₁.findConstModIdxCached? cname with
        | some j => if j != i then acc.alter cname fun prev => some ((prev.getD #[]).push i) else acc
        | none => acc).getD c #[]).toList =
      (init.getD c #[]).toList ++
        (names.filter fun cname =>
          cname == c && match env.constants.map₁.findConstModIdxCached? cname with
            | some j => j != i
            | none => false).map fun _ => i := by
  induction names generalizing init with
  | nil => simp
  | cons cname rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih]
    cases hj : env.constants.map₁.findConstModIdxCached? cname with
    | none => simp
    | some j =>
      by_cases hne : j ≠ i
      · have hbt : (j != i) = true := bne_iff_ne.mpr hne
        simp only [hbt, Bool.and_true, ↓reduceIte]
        by_cases hce : cname = c
        · subst hce
          have hget : ((init.alter cname fun prev => some ((prev.getD #[]).push i)).getD cname #[]).toList =
              (init.getD cname #[]).toList ++ [i] := by
            simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter_self,
              Option.getD_some, Array.toList_push]
          rw [hget]
          simp
        · have hcf : (cname == c) = false := beq_false_of_ne hce
          have hget : (init.alter cname fun prev => some ((prev.getD #[]).push i)).getD c #[] = init.getD c #[] := by
            simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter, hcf, Bool.false_eq_true, ↓reduceIte]
          simp [hcf, hget]
      · have hbf : (j != i) = false := by
          cases h0 : (j != i)
          · rfl
          · exact absurd (bne_iff_ne.mp h0) hne
        simp [hbf]

theorem addIndirectUses_spec (i : ModuleIdx)
    (init : Std.HashMap Name (Array ModuleIdx)) (uses : List Lean.IndirectModUse) (c : Name) :
    ((uses.foldl (init := init) fun acc e =>
        acc.alter e.declName fun prev => some ((prev.getD #[]).push i)).getD c #[]).toList.map (·.toNat) =
      (init.getD c #[]).toList.map (·.toNat) ++
        (uses.filter fun e => e.declName == c).map fun _ => i.toNat := by
  induction uses generalizing init with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [ih]
    by_cases hce : e.declName = c
    · subst hce
      have hget : ((init.alter e.declName fun prev => some ((prev.getD #[]).push i)).getD e.declName #[]).toList.map (·.toNat) =
          (init.getD e.declName #[]).toList.map (·.toNat) ++ [i.toNat] := by
        simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter_self]
        rw [Option.getD_some, Array.toList_push, List.map_append]
        rfl
      rw [hget]
      simp
    · have hcf : (e.declName == c) = false := beq_false_of_ne hce
      have hget : (init.alter e.declName fun prev => some ((prev.getD #[]).push i)).getD c #[] = init.getD c #[] := by
        simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter, hcf, Bool.false_eq_true, ↓reduceIte]
      simp [hcf, hget]

theorem collectModuleTransDeps_ok_iff (env : Environment) (transDeps : Array TransImps)
    (init : TransImps) (imps : List Import) :
    (∃ out, collectModuleTransDeps env transDeps init imps = .ok out) ↔
      ∀ imp ∈ imps, ∃ j depTrans,
        env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
  induction imps generalizing init with
  | nil => simp [collectModuleTransDeps]
  | cons imp rest ih =>
    unfold collectModuleTransDeps
    cases hj : env.getModuleIdx? imp.module with
    | none =>
      simp only [reduceCtorEq, exists_false, false_iff]
      intro hall
      obtain ⟨_, _, h, _⟩ := hall imp List.mem_cons_self
      rw [hj] at h; cases h
    | some j =>
      cases htd : transDeps[j.toNat]? with
      | none =>
        simp only [htd, reduceCtorEq, exists_false, false_iff]
        intro hall
        obtain ⟨_, _, h1, h2⟩ := hall imp List.mem_cons_self
        rw [hj] at h1; cases h1; rw [htd] at h2; cases h2
      | some depTrans =>
        simp only [htd]
        rw [ih (addTransitiveImps init imp j.toNat depTrans)]
        constructor
        · intro h x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨j, depTrans, hj, htd⟩
          · exact h x hx'
        · intro h x hx
          exact h x (List.mem_cons_of_mem _ hx)

theorem collectModuleTransDeps_spec (env : Environment) (transDeps : Array TransImps)
    (trans : Nat → TransSpec)
    (htd : ∀ k (t : TransImps), transDeps[k]? = some t → (transImpsToSpec t).Equiv (trans k))
    (init out : TransImps) (imps : List Import)
    (h : collectModuleTransDeps env transDeps init imps = .ok out) :
    (transImpsToSpec out).Equiv ((transImpsToSpec init).union (unionTransList env trans imps)) := by
  induction imps generalizing init with
  | nil =>
    unfold collectModuleTransDeps at h
    cases h
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      simp [TransSpec.union, unionTransList, TransSpec.empty]
  | cons imp rest ih =>
    unfold collectModuleTransDeps at h
    cases hj : env.getModuleIdx? imp.module with
    | none => simp only [hj] at h; cases h
    | some j =>
      simp only [hj] at h
      cases hd : transDeps[j.toNat]? with
      | none => simp only [hd] at h; cases h
      | some depTrans =>
        simp only [hd] at h
        have hstep := ih (addTransitiveImps init imp j.toNat depTrans) h
        unfold unionTransList
        rw [hj]
        have h1 : (transImpsToSpec (addTransitiveImps init imp j.toNat depTrans)).Equiv
            ((transImpsToSpec init).union (TransSpec.importContrib imp j.toNat (trans j.toNat))) :=
          (addTransitiveImps_toSpec init imp j.toNat depTrans).trans
            (TransSpec.Equiv.union (TransSpec.Equiv.refl _)
              (TransSpec.Equiv.importContrib imp j.toNat (htd j.toNat depTrans hd)))
        refine hstep.trans ((TransSpec.Equiv.union h1 (TransSpec.Equiv.refl _)).trans ?_)
        exact ⟨fun _ => or_assoc, fun _ => or_assoc, fun _ => or_assoc, fun _ => or_assoc⟩

theorem collectTransDepsAux_spec (env : Environment)
    (indInit : Std.HashMap Name (Array ModuleIdx))
    (altInit : Std.HashMap Name (Array Nat))
    (tdInit : Array TransImps) (revInit : Bitset)
    (idxs : List Nat) (start : Nat)
    (hidxs : idxs = List.range' start idxs.length)
    (hsize : tdInit.size = start) :
    ∀ indOut altOut tdOut revOut,
      collectTransDepsAux env indInit altInit tdInit revInit idxs = .ok (indOut, altOut, tdOut, revOut) →
      tdOut.size = start + idxs.length ∧
      (∀ k < start, tdOut[k]? = tdInit[k]?) ∧
      (∀ i, start ≤ i → i < start + idxs.length →
        ∃ mod t, env.header.moduleData[i]? = some mod ∧
          tdOut[i]? = some t ∧
          (∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j ∧ j.toNat < i) ∧
          (transImpsToSpec t).Equiv (unionTransList env (fun k => (tdOut[k]?.map transImpsToSpec).getD TransSpec.empty) mod.imports.toList)) ∧
      (∀ c, (indOut.getD c #[]).toList.map (·.toNat) =
        (indInit.getD c #[]).toList.map (·.toNat) ++
          idxs.flatMap fun (i : Nat) => ((Lean.getIndirectModUses env i).toList.filter fun e => e.declName == c).map fun _ => i) ∧
      (∀ c, (altOut.getD c #[]).toList =
        (altInit.getD c #[]).toList ++
          idxs.flatMap fun i =>
            match env.header.moduleData[i]? with
            | none => []
            | some mod =>
              (mod.constNames.toList.filter fun cname =>
                cname == c && match env.constants.map₁.findConstModIdxCached? cname with
                  | some j => j != i
                  | none => false).map fun _ => i) ∧
      (∀ j, revOut.has j = true ↔
        revInit.has j = true ∨ (j ∈ idxs ∧ Lean.isExtraRevModUse env j = true)) := by
  induction idxs generalizing indInit altInit tdInit revInit start with
  | nil =>
    intro indOut altOut tdOut revOut h
    unfold collectTransDepsAux at h
    cases h
    refine ⟨by simp [hsize], fun k _ => rfl, fun i h1 h2 => by simp at h2; omega,
      fun c => by simp, fun c => by simp, fun j => by simp⟩
  | cons i rest ih =>
    intro indOut altOut tdOut revOut h
    have hiStart : i = start := by
      simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hidxs
      exact hidxs.1
    subst hiStart
    have hrest : rest = List.range' (i + 1) rest.length := by
      simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hidxs
      exact hidxs.2
    unfold collectTransDepsAux at h
    dsimp only at h
    cases hmd : env.header.moduleData[i]? with
    | none => simp only [hmd] at h; cases h
    | some mod =>
      simp only [hmd] at h
      cases hct : collectModuleTransDeps env tdInit {} mod.imports.toList with
      | error e => simp only [hct] at h; cases h
      | ok t =>
        simp only [hct] at h
        let ind1 := (Lean.getIndirectModUses env i).foldl (init := indInit) fun acc e =>
          acc.alter e.declName fun prev => some ((prev.getD #[]).push i)
        let rev1 := if Lean.isExtraRevModUse env i then revInit.union (Bitset.singleton i) else revInit
        let alt1 := addAltOwners env i altInit mod.constNames
        obtain ⟨hsz, hpre, hmods, hind, halt, hrev⟩ :=
          ih ind1 alt1 (tdInit.push t) rev1 (i + 1) hrest (by rw [Array.size_push, hsize])
            indOut altOut tdOut revOut h
        have himps : ∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j ∧ j.toNat < i := by
          intro imp himp
          obtain ⟨j, dep, hj, hget⟩ := (collectModuleTransDeps_ok_iff env tdInit {} mod.imports.toList).mp ⟨t, hct⟩ imp himp
          have hlt : j.toNat < tdInit.size := by
            cases hlt' : Nat.decLt j.toNat tdInit.size with
            | isTrue ht => exact ht
            | isFalse hf =>
              have hge : tdInit.size ≤ j.toNat := Nat.le_of_not_lt hf
              rw [Array.getElem?_eq_none hge] at hget
              cases hget
          exact ⟨j, hj, hsize ▸ hlt⟩
        have hti : tdOut[i]? = some t := by
          rw [hpre i (Nat.lt_succ_self i), Array.getElem?_push, hsize]
          simp
        refine ⟨by simp [List.length_cons]; omega, fun k hk => ?_, fun k hk1 hk2 => ?_,
          fun c => ?_, fun c => ?_, fun j => ?_⟩
        · have hlt : k < tdInit.size := hsize.symm ▸ hk
          rw [hpre k (by omega), Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
        · by_cases hki : k = i
          · subst hki
            refine ⟨mod, t, hmd, hti, himps, ?_⟩
            have hspec := collectModuleTransDeps_spec env tdInit
              (fun m => (tdOut[m]?.map transImpsToSpec).getD TransSpec.empty)
              (fun m tm htm => by
                have hlt : m < tdInit.size := by
                  cases hlt' : Nat.decLt m tdInit.size with
                  | isTrue ht => exact ht
                  | isFalse hf => rw [Array.getElem?_eq_none (Nat.le_of_not_lt hf)] at htm; cases htm
                have hgetOut : tdOut[m]? = some tm := by
                  rw [hpre m (by omega), Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt, htm]
                simp [hgetOut, TransSpec.Equiv.refl])
              {} t mod.imports.toList hct
            refine hspec.trans ((TransSpec.Equiv.union transImps_toSpec_empty (TransSpec.Equiv.refl _)).trans ?_)
            refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
              simp [TransSpec.union, TransSpec.empty]
          · exact hmods k (by omega) (by simp [List.length_cons] at hk2; omega)
        · rw [hind c]
          have h1 : (ind1.getD c #[]).toList.map (·.toNat) =
              (indInit.getD c #[]).toList.map (·.toNat) ++
                ((Lean.getIndirectModUses env i).toList.filter fun e => e.declName == c).map fun _ => i := by
            dsimp only [ind1]
            rw [← Array.foldl_toList]
            exact addIndirectUses_spec i indInit (Lean.getIndirectModUses env i).toList c
          rw [h1, List.flatMap_cons, List.append_assoc]
        · rw [halt c]
          have h1 : (alt1.getD c #[]).toList =
              (altInit.getD c #[]).toList ++
                (mod.constNames.toList.filter fun cname =>
                  cname == c && match env.constants.map₁.findConstModIdxCached? cname with
                    | some j => j != i
                    | none => false).map fun _ => i := by
            dsimp only [alt1, addAltOwners]
            rw [← Array.foldl_toList]
            exact addAltOwners_spec env i altInit mod.constNames.toList c
          rw [h1, List.flatMap_cons, hmd, List.append_assoc]
        · rw [hrev j]
          simp only [List.mem_cons]
          cases hex : Lean.isExtraRevModUse env i with
          | true =>
            simp only [rev1, hex, ↓reduceIte, bitset_has_union, bitset_has_singleton, Bool.or_eq_true, beq_iff_eq]
            constructor
            · rintro ((h0 | rfl) | ⟨hr, hrx⟩)
              · exact .inl h0
              · exact .inr ⟨.inl rfl, hex⟩
              · exact .inr ⟨.inr hr, hrx⟩
            · rintro (h0 | ⟨rfl | hr, hrx⟩)
              · exact .inl (.inl h0)
              · exact .inl (.inr rfl)
              · exact .inr ⟨hr, hrx⟩
          | false =>
            simp only [rev1, hex, Bool.false_eq_true, ↓reduceIte]
            constructor
            · rintro (h0 | ⟨hr, hrx⟩)
              · exact .inl h0
              · exact .inr ⟨.inr hr, hrx⟩
            · rintro (h0 | ⟨rfl | hr, hrx⟩)
              · exact .inl h0
              · rw [hex] at hrx; cases hrx
              · exact .inr ⟨hr, hrx⟩

theorem collectTransDepsAux_exists (env : Environment)
    (indInit : Std.HashMap Name (Array ModuleIdx))
    (altInit : Std.HashMap Name (Array Nat))
    (tdInit : Array TransImps) (revInit : Bitset)
    (idxs : List Nat) (start : Nat)
    (hidxs : idxs = List.range' start idxs.length)
    (hsize : tdInit.size = start)
    (hwf : ∀ i, start ≤ i → i < start + idxs.length →
      ∃ mod, env.header.moduleData[i]? = some mod ∧
        ∀ imp ∈ mod.imports.toList, ∃ j, env.getModuleIdx? imp.module = some j ∧ j.toNat < i) :
    ∃ res, collectTransDepsAux env indInit altInit tdInit revInit idxs = .ok res := by
  induction idxs generalizing indInit altInit tdInit revInit start with
  | nil => exact ⟨_, rfl⟩
  | cons i rest ih =>
    have hiStart : i = start := by
      simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hidxs
      exact hidxs.1
    subst hiStart
    have hrest : rest = List.range' (i + 1) rest.length := by
      simp only [List.length_cons, List.range'_succ, List.cons.injEq] at hidxs
      exact hidxs.2
    obtain ⟨mod, hmd, himps⟩ := hwf i (Nat.le_refl i) (by simp [List.length_cons])
    have hct : ∃ t, collectModuleTransDeps env tdInit {} mod.imports.toList = .ok t := by
      rw [collectModuleTransDeps_ok_iff]
      intro imp himp
      obtain ⟨j, hj, hlt⟩ := himps imp himp
      have hlt' : j.toNat < tdInit.size := hsize.symm ▸ hlt
      exact ⟨j, tdInit[j.toNat]'hlt', hj, Array.getElem?_eq_getElem hlt'⟩
    obtain ⟨t, ht⟩ := hct
    unfold collectTransDepsAux
    simp only [hmd, ht]
    exact ih _ _ (tdInit.push t) _ (i + 1) hrest (by rw [Array.size_push, hsize])
      (fun k hk1 hk2 => hwf k (by omega) (by simp [List.length_cons]; omega))

theorem collectTransDeps_ok_iff (env : Environment) :
    (∃ res, collectTransDeps env = .ok res) ↔
      ∃ trans, EnvImportsWellFormed env trans := by
  have hrange : List.range env.header.moduleData.size = List.range' 0 (List.range env.header.moduleData.size).length := by
    rw [List.length_range, List.range_eq_range']
  constructor
  · rintro ⟨⟨indOut, altOut, tdOut, revOut⟩, h⟩
    obtain ⟨hsz, _, hmods, _, _, _⟩ :=
      collectTransDepsAux_spec env {} {} #[] Bitset.empty (List.range env.header.moduleData.size) 0 hrange rfl
        indOut altOut tdOut revOut h
    refine ⟨fun k => (tdOut[k]?.map transImpsToSpec).getD TransSpec.empty, fun i hi => ?_⟩
    obtain ⟨mod, t, hmd, htd, himps, heq⟩ := hmods i (Nat.zero_le i) (by simpa using hi)
    exact ⟨mod, hmd, himps, by simpa [htd] using heq⟩
  · rintro ⟨trans, hwf⟩
    exact collectTransDepsAux_exists env {} {} #[] Bitset.empty (List.range env.header.moduleData.size) 0 hrange rfl
      (fun i _ hi => by
        obtain ⟨mod, hmd, himps, _⟩ := hwf i (by simpa using hi)
        exact ⟨mod, hmd, himps⟩)

theorem collectTransDeps_ok (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (transDeps : Array TransImps) (revPreserve : Bitset)
    (h : collectTransDeps env = .ok (indirectUses, altOwners, transDeps, revPreserve)) :
    transDeps.size = env.header.moduleData.size ∧
    EnvImportsWellFormed env (fun k => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty) ∧
    (∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c) ∧
    (∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c) ∧
    (∀ j, revPreserve.has j = true ↔ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true) := by
  have hrange : List.range env.header.moduleData.size = List.range' 0 (List.range env.header.moduleData.size).length := by
    rw [List.length_range, List.range_eq_range']
  obtain ⟨hsz, _, hmods, hind, halt, hrev⟩ :=
    collectTransDepsAux_spec env {} {} #[] Bitset.empty (List.range env.header.moduleData.size) 0 hrange rfl
      indirectUses altOwners transDeps revPreserve h
  refine ⟨by simpa using hsz, fun i hi => ?_, fun c => ?_, fun c => ?_, fun j => ?_⟩
  · obtain ⟨mod, t, hmd, htd, himps, heq⟩ := hmods i (Nat.zero_le i) (by simpa using hi)
    exact ⟨mod, hmd, himps, by simpa [htd] using heq⟩
  · simpa [indirectUsesSpec] using hind c
  · simpa [altOwnersSpec] using halt c
  · simpa [bitset_has_empty, List.mem_range] using hrev j

theorem addExtraModUses_ok_iff (env : Environment) (init : Needs) (uses : List (Name × Bool × Bool)) :
    (∃ out, addExtraModUses env init uses = .ok out) ↔
      ∀ u ∈ uses, ∃ j, env.getModuleIdx? u.1 = some j := by
  induction uses generalizing init with
  | nil => simp [addExtraModUses]
  | cons u rest ih =>
    rcases u with ⟨mod, isExp, isMeta⟩
    unfold addExtraModUses
    cases hj : env.getModuleIdx? mod with
    | none =>
      simp only [reduceCtorEq, exists_false, false_iff]
      intro hall
      obtain ⟨_, h⟩ := hall (mod, isExp, isMeta) List.mem_cons_self
      rw [hj] at h; cases h
    | some j =>
      rw [ih (init.addNeed j.toNat isExp false isMeta)]
      exact ⟨fun h v hv => (List.mem_cons.mp hv).elim (fun he => he ▸ ⟨j, hj⟩) (h v),
        fun h v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem addExtraModUses_spec (env : Environment) (init out : Needs)
    (uses : List (Name × Bool × Bool)) (h : addExtraModUses env init uses = .ok out) :
    (∀ j, out.dataPriv.has j = true ↔
      init.dataPriv.has j = true ∨ ∃ u ∈ uses, ∃ idx, env.getModuleIdx? u.1 = some idx ∧ idx.toNat = j) ∧
    (∀ j, out.dataPub.has j = true ↔
      init.dataPub.has j = true ∨ ∃ u ∈ uses, u.2.1 = true ∧ ∃ idx, env.getModuleIdx? u.1 = some idx ∧ idx.toNat = j) ∧
    (∀ j, out.irRuntime.has j = true ↔ init.irRuntime.has j = true) ∧
    (∀ j, out.irComptime.has j = true ↔
      init.irComptime.has j = true ∨ ∃ u ∈ uses, u.2.2 = true ∧ ∃ idx, env.getModuleIdx? u.1 = some idx ∧ idx.toNat = j) := by
  induction uses generalizing init with
  | nil =>
    unfold addExtraModUses at h; cases h
    simp
  | cons u rest ih =>
    rcases u with ⟨mod, isExp, isMeta⟩
    unfold addExtraModUses at h
    cases hj : env.getModuleIdx? mod with
    | none => rw [hj] at h; cases h
    | some idx =>
      rw [hj] at h
      obtain ⟨h1, h2, h3, h4⟩ := ih (init.addNeed idx.toNat isExp false isMeta) h
      have han := needs_toSpec_addNeed init idx.toNat isExp false isMeta
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · rw [h1 j]
        have heq : (init.addNeed idx.toNat isExp false isMeta).dataPriv.has j = true ↔
            init.dataPriv.has j = true ∨ j = idx.toNat := han.1 j
        rw [heq]
        simp only [List.mem_cons]
        constructor
        · rintro ((h0 | hjeq) | ⟨v, hv, k, hk, rfl⟩)
          · exact .inl h0
          · exact .inr ⟨(mod, isExp, isMeta), .inl rfl, idx, hj, hjeq.symm⟩
          · exact .inr ⟨v, .inr hv, k, hk, rfl⟩
        · rintro (h0 | ⟨v, rfl | hv, k, hk, rfl⟩)
          · exact .inl (.inl h0)
          · rw [hj] at hk; cases hk; exact .inl (.inr rfl)
          · exact .inr ⟨v, hv, k, hk, rfl⟩
      · rw [h2 j]
        have heq : (init.addNeed idx.toNat isExp false isMeta).dataPub.has j = true ↔
            (if isExp then init.dataPub.has j = true ∨ j = idx.toNat else init.dataPub.has j = true) := han.2.1 j
        rw [heq]
        cases isExp <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        · constructor
          · rintro (h0 | ⟨v, hv, he, k, hk, rfl⟩)
            · exact .inl h0
            · exact .inr ⟨v, .inr hv, he, k, hk, rfl⟩
          · rintro (h0 | ⟨v, rfl | hv, he, k, hk, rfl⟩)
            · exact .inl h0
            · cases he
            · exact .inr ⟨v, hv, he, k, hk, rfl⟩
        · constructor
          · rintro ((h0 | hjeq) | ⟨v, hv, he, k, hk, rfl⟩)
            · exact .inl h0
            · exact .inr ⟨(mod, true, isMeta), .inl rfl, rfl, idx, hj, hjeq.symm⟩
            · exact .inr ⟨v, .inr hv, he, k, hk, rfl⟩
          · rintro (h0 | ⟨v, rfl | hv, he, k, hk, rfl⟩)
            · exact .inl (.inl h0)
            · rw [hj] at hk; cases hk; exact .inl (.inr rfl)
            · exact .inr ⟨v, hv, he, k, hk, rfl⟩
      · rw [h3 j]
        exact han.2.2.1 j
      · rw [h4 j]
        have heq : (init.addNeed idx.toNat isExp false isMeta).irComptime.has j = true ↔
            (if isMeta then init.irComptime.has j = true ∨ j = idx.toNat else init.irComptime.has j = true) := han.2.2.2 j
        rw [heq]
        cases isMeta <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        · constructor
          · rintro (h0 | ⟨v, hv, hm, k, hk, rfl⟩)
            · exact .inl h0
            · exact .inr ⟨v, .inr hv, hm, k, hk, rfl⟩
          · rintro (h0 | ⟨v, rfl | hv, hm, k, hk, rfl⟩)
            · exact .inl h0
            · cases hm
            · exact .inr ⟨v, hv, hm, k, hk, rfl⟩
        · constructor
          · rintro ((h0 | hjeq) | ⟨v, hv, hm, k, hk, rfl⟩)
            · exact .inl h0
            · exact .inr ⟨(mod, isExp, true), .inl rfl, rfl, idx, hj, hjeq.symm⟩
            · exact .inr ⟨v, .inr hv, hm, k, hk, rfl⟩
          · rintro (h0 | ⟨v, rfl | hv, hm, k, hk, rfl⟩)
            · exact .inl (.inl h0)
            · rw [hj] at hk; cases hk; exact .inl (.inr rfl)
            · exact .inr ⟨v, hv, hm, k, hk, rfl⟩

theorem resolveOwner_spec (selfAvail : Needs) (altOwners : Std.HashMap Name (Array Nat))
    (env : Environment) (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (c : Name) (primary : Nat) (needPub : Bool) :
    ResolveOwnerSpec (needsToSpec selfAvail) env c primary needPub
      (resolveOwner selfAvail altOwners c primary needPub) := by
  unfold resolveOwner
  have hfit : ∀ x, ((if needPub then selfAvail.dataPub.has x else selfAvail.dataPriv.has x) = true) ↔
      FitsOwner (needsToSpec selfAvail) needPub x := fun x => by
    cases needPub <;> rfl
  cases hpf : (if needPub then selfAvail.dataPub.has primary else selfAvail.dataPriv.has primary) with
  | true =>
    exact .inl ⟨(hfit primary).mp hpf, rfl⟩
  | false =>
    refine .inr ⟨(fun hp => by have := (hfit primary).mpr hp; rw [hpf] at this; cases this), ?_⟩
    cases hget : altOwners.get? c with
    | none =>
      have hempty : altOwnersSpec env c = [] := by
        rw [← halt c]
        simp [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
      rw [hempty]
      exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
    | some alts =>
      have halts : alts.toList = altOwnersSpec env c := by
        rw [← halt c]
        simp [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
      rw [← halts]
      have hfind1 := firstMatching_of_find? (fun j => if needPub then selfAvail.dataPub.has j else selfAvail.dataPriv.has j) alts.toList
      rw [Array.find?_toList] at hfind1
      cases hf1 : alts.find? (fun j => if needPub then selfAvail.dataPub.has j else selfAvail.dataPriv.has j) with
      | some j =>
        rw [hf1] at hfind1
        simp only [hf1]
        exact .inl ⟨j, (FirstMatching.congr hfit).mp hfind1, rfl⟩
      | none =>
        rw [hf1] at hfind1
        simp only [hf1]
        refine .inr ⟨(FirstMatching.congr hfit).mp hfind1, ?_⟩
        have hfind2 := firstMatching_of_find? (fun j => selfAvail.dataPriv.has j) alts.toList
        rw [Array.find?_toList] at hfind2
        cases hf2 : alts.find? (fun j => selfAvail.dataPriv.has j) with
        | some j =>
          rw [hf2] at hfind2
          exact .inl ⟨j, hfind2, rfl⟩
        | none =>
          rw [hf2] at hfind2
          exact .inr ⟨hfind2, rfl⟩

theorem indirectFold_spec (selfAvail : Needs) (needPub : Bool) (mods : List ModuleIdx) (init : Needs) :
    let res := mods.foldl (init := init) fun deps indMod =>
      let idx := indMod.toNat
      if needPub && selfAvail.dataPub.has idx then
        deps.addNeed idx true false false
      else if selfAvail.dataPriv.has idx then
        deps.addNeed idx false false false
      else deps
    (∀ j, res.dataPriv.has j = true ↔
      init.dataPriv.has j = true ∨ (j ∈ mods.map (·.toNat) ∧
        ((needPub = true ∧ selfAvail.dataPub.has j = true) ∨
         (¬ (needPub = true ∧ selfAvail.dataPub.has j = true) ∧ selfAvail.dataPriv.has j = true)))) ∧
    (∀ j, res.dataPub.has j = true ↔
      init.dataPub.has j = true ∨ (j ∈ mods.map (·.toNat) ∧ needPub = true ∧ selfAvail.dataPub.has j = true)) ∧
    (∀ j, res.irRuntime.has j = true ↔ init.irRuntime.has j = true) ∧
    (∀ j, res.irComptime.has j = true ↔ init.irComptime.has j = true) := by
  induction mods generalizing init with
  | nil => simp
  | cons m rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    by_cases hpub : needPub = true ∧ selfAvail.dataPub.has m.toNat = true
    · have hb : (needPub && selfAvail.dataPub.has m.toNat) = true := by simp [hpub]
      simp only [hb, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih (init.addNeed m.toNat true false false)
      have han := needs_toSpec_addNeed init m.toNat true false false
      refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · rw [h1 j]
        have ha1 : (init.addNeed m.toNat true false false).dataPriv.has j = true ↔
            init.dataPriv.has j = true ∨ j = m.toNat := han.1 j
        rw [ha1]
        constructor
        · rintro ((h0 | rfl) | ⟨hr, hcond⟩)
          · exact .inl h0
          · exact .inr ⟨.inl rfl, .inl hpub⟩
          · exact .inr ⟨.inr hr, hcond⟩
        · rintro (h0 | ⟨rfl | hr, hcond⟩)
          · exact .inl (.inl h0)
          · exact .inl (.inr rfl)
          · exact .inr ⟨hr, hcond⟩
      · rw [h2 j]
        have ha2 : (init.addNeed m.toNat true false false).dataPub.has j = true ↔
            init.dataPub.has j = true ∨ j = m.toNat := han.2.1 j
        rw [ha2]
        constructor
        · rintro ((h0 | rfl) | ⟨hr, hcond⟩)
          · exact .inl h0
          · exact .inr ⟨.inl rfl, hpub⟩
          · exact .inr ⟨.inr hr, hcond⟩
        · rintro (h0 | ⟨rfl | hr, hcond⟩)
          · exact .inl (.inl h0)
          · exact .inl (.inr rfl)
          · exact .inr ⟨hr, hcond⟩
      · rw [h3 j]; exact han.2.2.1 j
      · rw [h4 j]; exact han.2.2.2 j
    · have hb : (needPub && selfAvail.dataPub.has m.toNat) = false := by
        cases h0 : (needPub && selfAvail.dataPub.has m.toNat)
        · rfl
        · exact absurd (Bool.and_eq_true_iff.mp h0) hpub
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hpriv : selfAvail.dataPriv.has m.toNat = true
      · simp only [hpriv, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih (init.addNeed m.toNat false false false)
        have han := needs_toSpec_addNeed init m.toNat false false false
        refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
        · rw [h1 j]
          have ha1 : (init.addNeed m.toNat false false false).dataPriv.has j = true ↔
              init.dataPriv.has j = true ∨ j = m.toNat := han.1 j
          rw [ha1]
          constructor
          · rintro ((h0 | rfl) | ⟨hr, hcond⟩)
            · exact .inl h0
            · exact .inr ⟨.inl rfl, .inr ⟨hpub, hpriv⟩⟩
            · exact .inr ⟨.inr hr, hcond⟩
          · rintro (h0 | ⟨rfl | hr, hcond⟩)
            · exact .inl (.inl h0)
            · exact .inl (.inr rfl)
            · exact .inr ⟨hr, hcond⟩
        · rw [h2 j]
          have ha2 : (init.addNeed m.toNat false false false).dataPub.has j = true ↔
              init.dataPub.has j = true := han.2.1 j
          rw [ha2]
          constructor
          · rintro (h0 | ⟨hr, hcond⟩)
            · exact .inl h0
            · exact .inr ⟨.inr hr, hcond⟩
          · rintro (h0 | ⟨rfl | hr, hcond⟩)
            · exact .inl h0
            · exact absurd hcond hpub
            · exact .inr ⟨hr, hcond⟩
        · rw [h3 j]; exact han.2.2.1 j
        · rw [h4 j]; exact han.2.2.2 j
      · have hpf : selfAvail.dataPriv.has m.toNat = false := by
          cases h0 : selfAvail.dataPriv.has m.toNat
          · rfl
          · exact absurd h0 hpriv
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih init
        refine ⟨fun j => ?_, fun j => ?_, h3, h4⟩
        · rw [h1 j]
          constructor
          · rintro (h0 | ⟨hr, hcond⟩)
            · exact .inl h0
            · exact .inr ⟨.inr hr, hcond⟩
          · rintro (h0 | ⟨rfl | hr, hcond⟩)
            · exact .inl h0
            · rcases hcond with hp | ⟨_, hpr⟩
              · exact absurd hp hpub
              · exact absurd hpr hpriv
            · exact .inr ⟨hr, hcond⟩
        · rw [h2 j]
          constructor
          · rintro (h0 | ⟨hr, hcond⟩)
            · exact .inl h0
            · exact .inr ⟨.inr hr, hcond⟩
          · rintro (h0 | ⟨rfl | hr, hcond⟩)
            · exact .inl h0
            · exact absurd hcond hpub
            · exact .inr ⟨hr, hcond⟩

theorem foldl_insert_hashSet (names : List Name) (init : Std.HashSet Name) (x : Name) :
    (names.foldl (init := init) fun s n => s.insert n).contains x = true ↔
      init.contains x = true ∨ x ∈ names := by
  induction names generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h0) | hr)
      · exact .inr (.inl rfl)
      · exact .inl h0
      · exact .inr (.inr hr)
    · rintro (h0 | rfl | hr)
      · exact .inl (.inr h0)
      · exact .inl (.inl rfl)
      · exact .inr hr

theorem visitExprConsts_spec (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (hind : ∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c)
    (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (selfAvail : Needs) (modData : ModuleData) (selfConsts : Std.HashSet Name)
    (hself : ∀ x, selfConsts.contains x = true ↔ x ∈ modData.constNames.toList)
    (selfIdx : Nat) (needPub checkIR declIsMeta : Bool) (consts : List Name)
    (init : Needs) (cache : Std.HashMap Name Bool)
    (hcache : ReservedCacheValid env cache) :
    let res := consts.foldl (init := (init, cache)) fun acc c =>
      let (deps, cache) := acc
      let (dep?, cache) := getDepConstName? env cache c
      match dep? with
      | none => (deps, cache)
      | some c =>
        if selfConsts.contains c then (deps, cache)
        else
          match env.constants.map₁.findConstModIdxCached? c with
          | none => (deps, cache)
          | some j =>
            if j == selfIdx then (deps, cache)
            else
              let owner := resolveOwner selfAvail altOwners c j needPub
              let targetIsMeta := isDeclMeta' env c
              let needRuntime := checkIR && !declIsMeta && !targetIsMeta
              let needComptime := checkIR && declIsMeta && !targetIsMeta
              let deps := deps.addNeed owner needPub needRuntime needComptime
              let deps := (indirectUses.getD c #[]).foldl (init := deps) fun deps indMod =>
                let idx := indMod.toNat
                if needPub && selfAvail.dataPub.has idx then
                  deps.addNeed idx true false false
                else if selfAvail.dataPriv.has idx then
                  deps.addNeed idx false false false
                else deps
              (deps, cache)
    ReservedCacheValid env res.2 ∧
    (∀ j, res.1.dataPriv.has j = true ↔
      init.dataPriv.has j = true ∨ ∃ c ∈ consts, ∃ p r cm,
        ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p r cm) ∧
    (∀ j, res.1.dataPub.has j = true ↔
      init.dataPub.has j = true ∨ ∃ c ∈ consts, ∃ r cm,
        ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j true r cm) ∧
    (∀ j, res.1.irRuntime.has j = true ↔
      init.irRuntime.has j = true ∨ ∃ c ∈ consts, ∃ p cm,
        ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p true cm) ∧
    (∀ j, res.1.irComptime.has j = true ↔
      init.irComptime.has j = true ∨ ∃ c ∈ consts, ∃ p r,
        ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p r true) := by
  induction consts generalizing init cache with
  | nil =>
    simp [hcache]
  | cons c rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdep, hcache1⟩ := getDepConstName?_spec env cache c hcache
    rcases hd : getDepConstName? env cache c with ⟨dep?, cache1⟩
    rw [hd] at hdep hcache1
    dsimp only at hdep hcache1
    cases dep? with
    | none =>
      obtain ⟨hv, h1, h2, h3, h4⟩ := ih init cache1 hcache1
      refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · rw [h1 j]; simp only [List.mem_cons]
        constructor
        · rintro (h0 | ⟨x, hx, p, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, cm, hex⟩
        · rintro (h0 | ⟨x, rfl | hx, p, r, cm, hex⟩)
          · exact .inl h0
          · obtain ⟨_, _, hdn, _⟩ := hex; rw [← hdep] at hdn; cases hdn
          · exact .inr ⟨x, hx, p, r, cm, hex⟩
      · rw [h2 j]; simp only [List.mem_cons]
        constructor
        · rintro (h0 | ⟨x, hx, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, r, cm, hex⟩
        · rintro (h0 | ⟨x, rfl | hx, r, cm, hex⟩)
          · exact .inl h0
          · obtain ⟨_, _, hdn, _⟩ := hex; rw [← hdep] at hdn; cases hdn
          · exact .inr ⟨x, hx, r, cm, hex⟩
      · rw [h3 j]; simp only [List.mem_cons]
        constructor
        · rintro (h0 | ⟨x, hx, p, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, cm, hex⟩
        · rintro (h0 | ⟨x, rfl | hx, p, cm, hex⟩)
          · exact .inl h0
          · obtain ⟨_, _, hdn, _⟩ := hex; rw [← hdep] at hdn; cases hdn
          · exact .inr ⟨x, hx, p, cm, hex⟩
      · rw [h4 j]; simp only [List.mem_cons]
        constructor
        · rintro (h0 | ⟨x, hx, p, r, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, hex⟩
        · rintro (h0 | ⟨x, rfl | hx, p, r, hex⟩)
          · exact .inl h0
          · obtain ⟨_, _, hdn, _⟩ := hex; rw [← hdep] at hdn; cases hdn
          · exact .inr ⟨x, hx, p, r, hex⟩
    | some dep =>
      by_cases hsc : selfConsts.contains dep = true
      · simp only [hsc, ↓reduceIte]
        have hmemS : dep ∈ modData.constNames.toList := (hself dep).mp hsc
        obtain ⟨hv, h1, h2, h3, h4⟩ := ih init cache1 hcache1
        refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
        · rw [h1 j]; simp only [List.mem_cons]
          constructor
          · rintro (h0 | ⟨x, hx, p, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, cm, hex⟩
          · rintro (h0 | ⟨x, rfl | hx, p, r, cm, hex⟩)
            · exact .inl h0
            · obtain ⟨dep', _, hdn, hnm, _⟩ := hex; rw [← hdep] at hdn; cases hdn; exact absurd hmemS hnm
            · exact .inr ⟨x, hx, p, r, cm, hex⟩
        · rw [h2 j]; simp only [List.mem_cons]
          constructor
          · rintro (h0 | ⟨x, hx, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, r, cm, hex⟩
          · rintro (h0 | ⟨x, rfl | hx, r, cm, hex⟩)
            · exact .inl h0
            · obtain ⟨dep', _, hdn, hnm, _⟩ := hex; rw [← hdep] at hdn; cases hdn; exact absurd hmemS hnm
            · exact .inr ⟨x, hx, r, cm, hex⟩
        · rw [h3 j]; simp only [List.mem_cons]
          constructor
          · rintro (h0 | ⟨x, hx, p, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, cm, hex⟩
          · rintro (h0 | ⟨x, rfl | hx, p, cm, hex⟩)
            · exact .inl h0
            · obtain ⟨dep', _, hdn, hnm, _⟩ := hex; rw [← hdep] at hdn; cases hdn; exact absurd hmemS hnm
            · exact .inr ⟨x, hx, p, cm, hex⟩
        · rw [h4 j]; simp only [List.mem_cons]
          constructor
          · rintro (h0 | ⟨x, hx, p, r, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, hex⟩
          · rintro (h0 | ⟨x, rfl | hx, p, r, hex⟩)
            · exact .inl h0
            · obtain ⟨dep', _, hdn, hnm, _⟩ := hex; rw [← hdep] at hdn; cases hdn; exact absurd hmemS hnm
            · exact .inr ⟨x, hx, p, r, hex⟩
      · have hscf : selfConsts.contains dep = false := by
          cases h0 : selfConsts.contains dep; rfl; exact absurd h0 hsc
        have hnotS : dep ∉ modData.constNames.toList := fun hm => hsc ((hself dep).mpr hm)
        simp only [hscf, Bool.false_eq_true, ↓reduceIte]
        cases hmod : env.constants.map₁.findConstModIdxCached? dep with
        | none =>
          obtain ⟨hv, h1, h2, h3, h4⟩ := ih init cache1 hcache1
          refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
          · rw [h1 j]; simp only [List.mem_cons]
            constructor
            · rintro (h0 | ⟨x, hx, p, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, cm, hex⟩
            · rintro (h0 | ⟨x, rfl | hx, p, r, cm, hex⟩)
              · exact .inl h0
              · obtain ⟨_, _, hdn, _, hm', _⟩ := hex; rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'
              · exact .inr ⟨x, hx, p, r, cm, hex⟩
          · rw [h2 j]; simp only [List.mem_cons]
            constructor
            · rintro (h0 | ⟨x, hx, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, r, cm, hex⟩
            · rintro (h0 | ⟨x, rfl | hx, r, cm, hex⟩)
              · exact .inl h0
              · obtain ⟨_, _, hdn, _, hm', _⟩ := hex; rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'
              · exact .inr ⟨x, hx, r, cm, hex⟩
          · rw [h3 j]; simp only [List.mem_cons]
            constructor
            · rintro (h0 | ⟨x, hx, p, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, cm, hex⟩
            · rintro (h0 | ⟨x, rfl | hx, p, cm, hex⟩)
              · exact .inl h0
              · obtain ⟨_, _, hdn, _, hm', _⟩ := hex; rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'
              · exact .inr ⟨x, hx, p, cm, hex⟩
          · rw [h4 j]; simp only [List.mem_cons]
            constructor
            · rintro (h0 | ⟨x, hx, p, r, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, hex⟩
            · rintro (h0 | ⟨x, rfl | hx, p, r, hex⟩)
              · exact .inl h0
              · obtain ⟨_, _, hdn, _, hm', _⟩ := hex; rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'
              · exact .inr ⟨x, hx, p, r, hex⟩
        | some primary =>
          by_cases hsame : primary = selfIdx
          · have hbt : (primary == selfIdx) = true := beq_iff_eq.mpr hsame
            simp only [hbt, ↓reduceIte]
            obtain ⟨hv, h1, h2, h3, h4⟩ := ih init cache1 hcache1
            refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
            · rw [h1 j]; simp only [List.mem_cons]
              constructor
              · rintro (h0 | ⟨x, hx, p, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, r, cm, hex⟩)
                · exact .inl h0
                · obtain ⟨_, _, hdn, _, hm', hne', _⟩ := hex
                  rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'; exact absurd hsame hne'
                · exact .inr ⟨x, hx, p, r, cm, hex⟩
            · rw [h2 j]; simp only [List.mem_cons]
              constructor
              · rintro (h0 | ⟨x, hx, r, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, r, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, r, cm, hex⟩)
                · exact .inl h0
                · obtain ⟨_, _, hdn, _, hm', hne', _⟩ := hex
                  rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'; exact absurd hsame hne'
                · exact .inr ⟨x, hx, r, cm, hex⟩
            · rw [h3 j]; simp only [List.mem_cons]
              constructor
              · rintro (h0 | ⟨x, hx, p, cm, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, cm, hex⟩)
                · exact .inl h0
                · obtain ⟨_, _, hdn, _, hm', hne', _⟩ := hex
                  rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'; exact absurd hsame hne'
                · exact .inr ⟨x, hx, p, cm, hex⟩
            · rw [h4 j]; simp only [List.mem_cons]
              constructor
              · rintro (h0 | ⟨x, hx, p, r, hex⟩); exact .inl h0; exact .inr ⟨x, .inr hx, p, r, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, r, hex⟩)
                · exact .inl h0
                · obtain ⟨_, _, hdn, _, hm', hne', _⟩ := hex
                  rw [← hdep] at hdn; cases hdn; rw [hmod] at hm'; cases hm'; exact absurd hsame hne'
                · exact .inr ⟨x, hx, p, r, hex⟩
          · have hbf : (primary == selfIdx) = false := beq_false_of_ne hsame
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            let owner := resolveOwner selfAvail altOwners dep primary needPub
            let targetIsMeta := isDeclMeta' env dep
            let needRuntime := checkIR && !declIsMeta && !targetIsMeta
            let needComptime := checkIR && declIsMeta && !targetIsMeta
            let deps1 := init.addNeed owner needPub needRuntime needComptime
            let deps2 := (indirectUses.getD dep #[]).foldl (init := deps1) fun deps indMod =>
              let idx := indMod.toNat
              if needPub && selfAvail.dataPub.has idx then
                deps.addNeed idx true false false
              else if selfAvail.dataPriv.has idx then
                deps.addNeed idx false false false
              else deps
            have hros : ResolveOwnerSpec (needsToSpec selfAvail) env dep primary needPub owner :=
              resolveOwner_spec selfAvail altOwners env halt dep primary needPub
            have han := needs_toSpec_addNeed init owner needPub needRuntime needComptime
            have hif := indirectFold_spec selfAvail needPub (indirectUses.getD dep #[]).toList deps1
            have hdeps2 : deps2 = (indirectUses.getD dep #[]).toList.foldl (init := deps1) fun deps indMod =>
                let idx := indMod.toNat
                if needPub && selfAvail.dataPub.has idx then
                  deps.addNeed idx true false false
                else if selfAvail.dataPriv.has idx then
                  deps.addNeed idx false false false
                else deps := by
              simp only [deps2, ← Array.foldl_toList]
            obtain ⟨hv, h1, h2, h3, h4⟩ := ih deps2 cache1 hcache1
            have hindEq : (indirectUses.getD dep #[]).toList.map (·.toNat) = indirectUsesSpec env dep := hind dep
            have hstep1 (j : Nat) : deps2.dataPriv.has j = true ↔
                init.dataPriv.has j = true ∨ ∃ p r cm,
                  ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p r cm := by
              rw [hdeps2]
              have hi1 := hif.1 j
              have ha1 : deps1.dataPriv.has j = true ↔ init.dataPriv.has j = true ∨ j = owner := han.1 j
              rw [hi1, ha1, hindEq]
              constructor
              · rintro ((h0 | rfl) | ⟨hm, hcond⟩)
                · exact .inl h0
                · exact .inr ⟨needPub, needRuntime, needComptime, dep, primary, hdep.symm, hnotS, hmod, hsame,
                    .inl ⟨hros, rfl, rfl, rfl⟩⟩
                · rcases hcond with hpub | ⟨hnpub, hpr⟩
                  · exact .inr ⟨true, false, false, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inr ⟨hm, rfl, rfl, .inl ⟨hpub.1, hpub.2, rfl⟩⟩⟩
                  · exact .inr ⟨false, false, false, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inr ⟨hm, rfl, rfl, .inr ⟨hnpub, hpr, rfl⟩⟩⟩
              · rintro (h0 | ⟨p, r, cm, dep', pr', hdn, _, hmp, _, hbranch⟩)
                · exact .inl (.inl h0)
                · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                  rcases hbranch with ⟨hro', _, _, _⟩ | ⟨hm, _, _, hpub | hpriv⟩
                  · exact .inl (.inr (ResolveOwnerSpec.unique hro' hros))
                  · exact .inr ⟨hm, .inl ⟨hpub.1, hpub.2.1⟩⟩
                  · exact .inr ⟨hm, .inr ⟨hpriv.1, hpriv.2.1⟩⟩
            have hstep2 (j : Nat) : deps2.dataPub.has j = true ↔
                init.dataPub.has j = true ∨ ∃ r cm,
                  ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j true r cm := by
              rw [hdeps2]
              have hi2 := hif.2.1 j
              have ha2 : deps1.dataPub.has j = true ↔
                  (if needPub then init.dataPub.has j = true ∨ j = owner else init.dataPub.has j = true) := han.2.1 j
              rw [hi2, ha2, hindEq]
              cases needPub
              · simp only [Bool.false_eq_true, ↓reduceIte, false_and, and_false, or_false]
                constructor
                · intro h0; exact .inl h0
                · rintro (h0 | ⟨r, cm, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact h0
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨_, hpe, _, _⟩ | ⟨_, _, _, ⟨h1', _⟩ | ⟨_, _, h2'⟩⟩
                    · cases hpe
                    · cases h1'
                    · cases h2'
              · simp only [↓reduceIte, true_and]
                constructor
                · rintro ((h0 | rfl) | ⟨hm, hsp⟩)
                  · exact .inl h0
                  · exact .inr ⟨needRuntime, needComptime, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inl ⟨hros, rfl, rfl, rfl⟩⟩
                  · exact .inr ⟨false, false, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inr ⟨hm, rfl, rfl, .inl ⟨rfl, hsp, rfl⟩⟩⟩
                · rintro (h0 | ⟨r, cm, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact .inl (.inl h0)
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨hro', _, _, _⟩ | ⟨hm, _, _, ⟨_, hsp, _⟩ | ⟨_, _, h2'⟩⟩
                    · exact .inl (.inr (ResolveOwnerSpec.unique hro' hros))
                    · exact .inr ⟨hm, hsp⟩
                    · cases h2'
            have hstep3 (j : Nat) : deps2.irRuntime.has j = true ↔
                init.irRuntime.has j = true ∨ ∃ p cm,
                  ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p true cm := by
              rw [hdeps2]
              have hi3 := hif.2.2.1 j
              have ha3 : deps1.irRuntime.has j = true ↔
                  (if needRuntime then init.irRuntime.has j = true ∨ j = owner else init.irRuntime.has j = true) := han.2.2.1 j
              rw [hi3, ha3]
              cases hnr : needRuntime
              · simp only [Bool.false_eq_true, ↓reduceIte]
                constructor
                · intro h0; exact .inl h0
                · rintro (h0 | ⟨p, cm, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact h0
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨_, _, hre, _⟩ | ⟨_, hre, _, _⟩
                    · change true = needRuntime at hre; rw [hnr] at hre; cases hre
                    · cases hre
              · simp only [↓reduceIte]
                constructor
                · rintro (h0 | rfl)
                  · exact .inl h0
                  · exact .inr ⟨needPub, needComptime, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inl ⟨hros, rfl, hnr.symm, rfl⟩⟩
                · rintro (h0 | ⟨p, cm, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact .inl h0
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨hro', _, _, _⟩ | ⟨_, hre, _, _⟩
                    · exact .inr (ResolveOwnerSpec.unique hro' hros)
                    · cases hre
            have hstep4 (j : Nat) : deps2.irComptime.has j = true ↔
                init.irComptime.has j = true ∨ ∃ p r,
                  ExprConstNeed env (needsToSpec selfAvail) modData selfIdx needPub checkIR declIsMeta c j p r true := by
              rw [hdeps2]
              have hi4 := hif.2.2.2 j
              have ha4 : deps1.irComptime.has j = true ↔
                  (if needComptime then init.irComptime.has j = true ∨ j = owner else init.irComptime.has j = true) := han.2.2.2 j
              rw [hi4, ha4]
              cases hnc : needComptime
              · simp only [Bool.false_eq_true, ↓reduceIte]
                constructor
                · intro h0; exact .inl h0
                · rintro (h0 | ⟨p, r, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact h0
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨_, _, _, hce⟩ | ⟨_, _, hce, _⟩
                    · change true = needComptime at hce; rw [hnc] at hce; cases hce
                    · cases hce
              · simp only [↓reduceIte]
                constructor
                · rintro (h0 | rfl)
                  · exact .inl h0
                  · exact .inr ⟨needPub, needRuntime, dep, primary, hdep.symm, hnotS, hmod, hsame,
                      .inl ⟨hros, rfl, rfl, hnc.symm⟩⟩
                · rintro (h0 | ⟨p, r, dep', pr', hdn, _, hmp, _, hbranch⟩)
                  · exact .inl h0
                  · rw [← hdep] at hdn; cases hdn; rw [hmod] at hmp; cases hmp
                    rcases hbranch with ⟨hro', _, _, _⟩ | ⟨_, _, hce, _⟩
                    · exact .inr (ResolveOwnerSpec.unique hro' hros)
                    · cases hce
            refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
            · rw [h1 j, hstep1 j]; simp only [List.mem_cons]
              constructor
              · rintro ((h0 | ⟨p, r, cm, hex⟩) | ⟨x, hx, p, r, cm, hex⟩)
                · exact .inl h0
                · exact .inr ⟨c, .inl rfl, p, r, cm, hex⟩
                · exact .inr ⟨x, .inr hx, p, r, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, r, cm, hex⟩)
                · exact .inl (.inl h0)
                · exact .inl (.inr ⟨p, r, cm, hex⟩)
                · exact .inr ⟨x, hx, p, r, cm, hex⟩
            · rw [h2 j, hstep2 j]; simp only [List.mem_cons]
              constructor
              · rintro ((h0 | ⟨r, cm, hex⟩) | ⟨x, hx, r, cm, hex⟩)
                · exact .inl h0
                · exact .inr ⟨c, .inl rfl, r, cm, hex⟩
                · exact .inr ⟨x, .inr hx, r, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, r, cm, hex⟩)
                · exact .inl (.inl h0)
                · exact .inl (.inr ⟨r, cm, hex⟩)
                · exact .inr ⟨x, hx, r, cm, hex⟩
            · rw [h3 j, hstep3 j]; simp only [List.mem_cons]
              constructor
              · rintro ((h0 | ⟨p, cm, hex⟩) | ⟨x, hx, p, cm, hex⟩)
                · exact .inl h0
                · exact .inr ⟨c, .inl rfl, p, cm, hex⟩
                · exact .inr ⟨x, .inr hx, p, cm, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, cm, hex⟩)
                · exact .inl (.inl h0)
                · exact .inl (.inr ⟨p, cm, hex⟩)
                · exact .inr ⟨x, hx, p, cm, hex⟩
            · rw [h4 j, hstep4 j]; simp only [List.mem_cons]
              constructor
              · rintro ((h0 | ⟨p, r, hex⟩) | ⟨x, hx, p, r, hex⟩)
                · exact .inl h0
                · exact .inr ⟨c, .inl rfl, p, r, hex⟩
                · exact .inr ⟨x, .inr hx, p, r, hex⟩
              · rintro (h0 | ⟨x, rfl | hx, p, r, hex⟩)
                · exact .inl (.inl h0)
                · exact .inl (.inr ⟨p, r, hex⟩)
                · exact .inr ⟨x, hx, p, r, hex⟩

theorem constantsFold_spec (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (hind : ∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c)
    (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (selfAvail : Needs) (modData : ModuleData) (selfConsts : Std.HashSet Name)
    (hself : ∀ x, selfConsts.contains x = true ↔ x ∈ modData.constNames.toList)
    (selfIdx : Nat) (cis : List ConstantInfo)
    (init : Needs) (cache : Std.HashMap Name Bool)
    (hcache : ReservedCacheValid env cache) :
    let res := cis.foldl (init := (init, cache)) fun acc ci =>
      let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
      let isPub := pubCI?.isSome
      let declMeta := isDeclMeta' env ci.name
      let acc := visitExprNeeds env indirectUses altOwners selfAvail selfConsts selfIdx isPub false declMeta ci.type acc
      match ci.value? (allowOpaque := true) with
      | none => acc
      | some e =>
        let valPub := if declMeta then isPub else pubCI?.any (·.hasValue (allowOpaque := true))
        let checkIR := match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false
        visitExprNeeds env indirectUses altOwners selfAvail selfConsts selfIdx valPub checkIR declMeta e acc
    ReservedCacheValid env res.2 ∧
    (∀ j, res.1.dataPriv.has j = true ↔
      init.dataPriv.has j = true ∨ ∃ ci ∈ cis, ∃ p r cm,
        DeclNeeds env (needsToSpec selfAvail) modData selfIdx ci j p r cm) ∧
    (∀ j, res.1.dataPub.has j = true ↔
      init.dataPub.has j = true ∨ ∃ ci ∈ cis, ∃ r cm,
        DeclNeeds env (needsToSpec selfAvail) modData selfIdx ci j true r cm) ∧
    (∀ j, res.1.irRuntime.has j = true ↔
      init.irRuntime.has j = true ∨ ∃ ci ∈ cis, ∃ p cm,
        DeclNeeds env (needsToSpec selfAvail) modData selfIdx ci j p true cm) ∧
    (∀ j, res.1.irComptime.has j = true ↔
      init.irComptime.has j = true ∨ ∃ ci ∈ cis, ∃ p r,
        DeclNeeds env (needsToSpec selfAvail) modData selfIdx ci j p r true) := by
  induction cis generalizing init cache with
  | nil => simp [hcache]
  | cons ci rest ih =>
    simp only [List.foldl_cons]
    let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
    let isPub := pubCI?.isSome
    let declMeta := isDeclMeta' env ci.name
    have hty := visitExprConsts_spec env indirectUses altOwners hind halt selfAvail modData selfConsts
      hself selfIdx isPub false declMeta ci.type.getUsedConstants.toList init cache hcache
    let acc1 := visitExprNeeds env indirectUses altOwners selfAvail selfConsts selfIdx isPub false declMeta ci.type (init, cache)
    have hty' : ReservedCacheValid env acc1.2 ∧
        (∀ j, acc1.1.dataPriv.has j = true ↔
          init.dataPriv.has j = true ∨ ∃ c ∈ ci.type.getUsedConstants.toList, ∃ p r cm,
            ExprConstNeed env (needsToSpec selfAvail) modData selfIdx isPub false declMeta c j p r cm) ∧
        (∀ j, acc1.1.dataPub.has j = true ↔
          init.dataPub.has j = true ∨ ∃ c ∈ ci.type.getUsedConstants.toList, ∃ r cm,
            ExprConstNeed env (needsToSpec selfAvail) modData selfIdx isPub false declMeta c j true r cm) ∧
        (∀ j, acc1.1.irRuntime.has j = true ↔
          init.irRuntime.has j = true ∨ ∃ c ∈ ci.type.getUsedConstants.toList, ∃ p cm,
            ExprConstNeed env (needsToSpec selfAvail) modData selfIdx isPub false declMeta c j p true cm) ∧
        (∀ j, acc1.1.irComptime.has j = true ↔
          init.irComptime.has j = true ∨ ∃ c ∈ ci.type.getUsedConstants.toList, ∃ p r,
            ExprConstNeed env (needsToSpec selfAvail) modData selfIdx isPub false declMeta c j p r true) := by
      dsimp only [acc1, visitExprNeeds]
      rw [← Array.foldl_toList]
      exact hty
    cases hval : ci.value? (allowOpaque := true) with
    | none =>
      obtain ⟨hv, h1, h2, h3, h4⟩ := ih acc1.1 acc1.2 hty'.1
      refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · rw [h1 j, hty'.2.1 j]
        constructor
        · rintro ((h0 | ⟨c, hc, p, r, cm, hex⟩) | ⟨x, hx, p, r, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, r, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, r, cm, hd⟩
        · rintro (h0 | ⟨x, hx, p, r, cm, hd⟩)
          · exact .inl (.inl h0)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e, he, _⟩
              · exact .inl (.inr ⟨c, hc, p, r, cm, hex⟩)
              · rw [hval] at he; cases he
            · exact .inr ⟨x, hx', p, r, cm, hd⟩
      · rw [h2 j, hty'.2.2.1 j]
        constructor
        · rintro ((h0 | ⟨c, hc, r, cm, hex⟩) | ⟨x, hx, r, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, r, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, r, cm, hd⟩
        · rintro (h0 | ⟨x, hx, r, cm, hd⟩)
          · exact .inl (.inl h0)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e, he, _⟩
              · exact .inl (.inr ⟨c, hc, r, cm, hex⟩)
              · rw [hval] at he; cases he
            · exact .inr ⟨x, hx', r, cm, hd⟩
      · rw [h3 j, hty'.2.2.2.1 j]
        constructor
        · rintro ((h0 | ⟨c, hc, p, cm, hex⟩) | ⟨x, hx, p, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, cm, hd⟩
        · rintro (h0 | ⟨x, hx, p, cm, hd⟩)
          · exact .inl (.inl h0)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e, he, _⟩
              · exact .inl (.inr ⟨c, hc, p, cm, hex⟩)
              · rw [hval] at he; cases he
            · exact .inr ⟨x, hx', p, cm, hd⟩
      · rw [h4 j, hty'.2.2.2.2 j]
        constructor
        · rintro ((h0 | ⟨c, hc, p, r, hex⟩) | ⟨x, hx, p, r, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, r, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, r, hd⟩
        · rintro (h0 | ⟨x, hx, p, r, hd⟩)
          · exact .inl (.inl h0)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e, he, _⟩
              · exact .inl (.inr ⟨c, hc, p, r, hex⟩)
              · rw [hval] at he; cases he
            · exact .inr ⟨x, hx', p, r, hd⟩
    | some e =>
      let valPub := if declMeta then isPub else pubCI?.any (·.hasValue (allowOpaque := true))
      let checkIR := match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false
      have hvSpec := visitExprConsts_spec env indirectUses altOwners hind halt selfAvail modData selfConsts
        hself selfIdx valPub checkIR declMeta e.getUsedConstants.toList acc1.1 acc1.2 hty'.1
      let acc2 := visitExprNeeds env indirectUses altOwners selfAvail selfConsts selfIdx valPub checkIR declMeta e acc1
      have hv' : ReservedCacheValid env acc2.2 ∧
          (∀ j, acc2.1.dataPriv.has j = true ↔
            acc1.1.dataPriv.has j = true ∨ ∃ c ∈ e.getUsedConstants.toList, ∃ p r cm,
              ExprConstNeed env (needsToSpec selfAvail) modData selfIdx valPub checkIR declMeta c j p r cm) ∧
          (∀ j, acc2.1.dataPub.has j = true ↔
            acc1.1.dataPub.has j = true ∨ ∃ c ∈ e.getUsedConstants.toList, ∃ r cm,
              ExprConstNeed env (needsToSpec selfAvail) modData selfIdx valPub checkIR declMeta c j true r cm) ∧
          (∀ j, acc2.1.irRuntime.has j = true ↔
            acc1.1.irRuntime.has j = true ∨ ∃ c ∈ e.getUsedConstants.toList, ∃ p cm,
              ExprConstNeed env (needsToSpec selfAvail) modData selfIdx valPub checkIR declMeta c j p true cm) ∧
          (∀ j, acc2.1.irComptime.has j = true ↔
            acc1.1.irComptime.has j = true ∨ ∃ c ∈ e.getUsedConstants.toList, ∃ p r,
              ExprConstNeed env (needsToSpec selfAvail) modData selfIdx valPub checkIR declMeta c j p r true) := by
        dsimp only [acc2, visitExprNeeds]
        rw [← Array.foldl_toList]
        exact hvSpec
      obtain ⟨hv, h1, h2, h3, h4⟩ := ih acc2.1 acc2.2 hv'.1
      refine ⟨hv, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · refine (h1 j).trans ((or_congr ((hv'.2.1 j).trans (or_congr (hty'.2.1 j) Iff.rfl)) Iff.rfl).trans ?_)
        constructor
        · rintro (((h0 | ⟨c, hc, p, r, cm, hex⟩) | ⟨c, hc, p, r, cm, hex⟩) | ⟨x, hx, p, r, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, r, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨ci, List.mem_cons_self, p, r, cm, .inr ⟨e, hval, c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, r, cm, hd⟩
        · rintro (h0 | ⟨x, hx, p, r, cm, hd⟩)
          · exact .inl (.inl (.inl h0))
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e', he', c, hc, hex⟩
              · exact .inl (.inl (.inr ⟨c, hc, p, r, cm, hex⟩))
              · rw [hval] at he'; cases he'; exact .inl (.inr ⟨c, hc, p, r, cm, hex⟩)
            · exact .inr ⟨x, hx', p, r, cm, hd⟩
      · refine (h2 j).trans ((or_congr ((hv'.2.2.1 j).trans (or_congr (hty'.2.2.1 j) Iff.rfl)) Iff.rfl).trans ?_)
        constructor
        · rintro (((h0 | ⟨c, hc, r, cm, hex⟩) | ⟨c, hc, r, cm, hex⟩) | ⟨x, hx, r, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, r, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨ci, List.mem_cons_self, r, cm, .inr ⟨e, hval, c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, r, cm, hd⟩
        · rintro (h0 | ⟨x, hx, r, cm, hd⟩)
          · exact .inl (.inl (.inl h0))
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e', he', c, hc, hex⟩
              · exact .inl (.inl (.inr ⟨c, hc, r, cm, hex⟩))
              · rw [hval] at he'; cases he'; exact .inl (.inr ⟨c, hc, r, cm, hex⟩)
            · exact .inr ⟨x, hx', r, cm, hd⟩
      · refine (h3 j).trans ((or_congr ((hv'.2.2.2.1 j).trans (or_congr (hty'.2.2.2.1 j) Iff.rfl)) Iff.rfl).trans ?_)
        constructor
        · rintro (((h0 | ⟨c, hc, p, cm, hex⟩) | ⟨c, hc, p, cm, hex⟩) | ⟨x, hx, p, cm, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, cm, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨ci, List.mem_cons_self, p, cm, .inr ⟨e, hval, c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, cm, hd⟩
        · rintro (h0 | ⟨x, hx, p, cm, hd⟩)
          · exact .inl (.inl (.inl h0))
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e', he', c, hc, hex⟩
              · exact .inl (.inl (.inr ⟨c, hc, p, cm, hex⟩))
              · rw [hval] at he'; cases he'; exact .inl (.inr ⟨c, hc, p, cm, hex⟩)
            · exact .inr ⟨x, hx', p, cm, hd⟩
      · refine (h4 j).trans ((or_congr ((hv'.2.2.2.2 j).trans (or_congr (hty'.2.2.2.2 j) Iff.rfl)) Iff.rfl).trans ?_)
        constructor
        · rintro (((h0 | ⟨c, hc, p, r, hex⟩) | ⟨c, hc, p, r, hex⟩) | ⟨x, hx, p, r, hd⟩)
          · exact .inl h0
          · exact .inr ⟨ci, List.mem_cons_self, p, r, .inl ⟨c, hc, hex⟩⟩
          · exact .inr ⟨ci, List.mem_cons_self, p, r, .inr ⟨e, hval, c, hc, hex⟩⟩
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, p, r, hd⟩
        · rintro (h0 | ⟨x, hx, p, r, hd⟩)
          · exact .inl (.inl (.inl h0))
          · rcases List.mem_cons.mp hx with rfl | hx'
            · rcases hd with ⟨c, hc, hex⟩ | ⟨e', he', c, hc, hex⟩
              · exact .inl (.inl (.inr ⟨c, hc, p, r, hex⟩))
              · rw [hval] at he'; cases he'; exact .inl (.inr ⟨c, hc, p, r, hex⟩)
            · exact .inr ⟨x, hx', p, r, hd⟩

theorem calcModuleNeeds_ok_iff (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (selfAvail : Needs) (i : Nat) (cache : Std.HashMap Name Bool) :
    (∃ res, calcModuleNeeds env indirectUses altOwners selfAvail i cache = .ok res) ↔
      (∃ modData, env.header.moduleData[i]? = some modData) ∧
      ∀ u ∈ (Lean.getExtraModUses env i).toList, ∃ j, env.getModuleIdx? u.module = some j := by
  unfold calcModuleNeeds
  cases hmd : env.header.moduleData[i]? with
  | none => simp
  | some modData =>
    dsimp only
    let foldRes := modData.constants.foldl (init := ({}, cache)) fun acc ci =>
        let pubCI? := if Lean.isPrivateName ci.name then none else (env.setExporting true).find? ci.name
        let isPub := pubCI?.isSome
        let declMeta := isDeclMeta' env ci.name
        let acc := visitExprNeeds env indirectUses altOwners selfAvail
          (modData.constNames.foldl (init := ({} : Std.HashSet Name)) fun s n => s.insert n) i isPub false declMeta ci.type acc
        match ci.value? (allowOpaque := true) with
        | none => acc
        | some e =>
          let valPub := if declMeta then isPub else pubCI?.any (·.hasValue (allowOpaque := true))
          let checkIR := match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false
          visitExprNeeds env indirectUses altOwners selfAvail
            (modData.constNames.foldl (init := ({} : Std.HashSet Name)) fun s n => s.insert n) i valPub checkIR declMeta e acc
    have hadd := addExtraModUses_ok_iff env foldRes.1
      ((Lean.getExtraModUses env i).toList.map fun u => (u.module, u.isExported, u.isMeta))
    constructor
    · rintro ⟨res, h⟩
      split at h
      · cases h
      · rename_i withExtra hok
        refine ⟨⟨modData, rfl⟩, fun u hu => ?_⟩
        exact hadd.mp ⟨withExtra, hok⟩ (u.module, u.isExported, u.isMeta)
          (List.mem_map_of_mem (f := fun u => (u.module, u.isExported, u.isMeta)) hu)
    · rintro ⟨_, hall⟩
      have hok : ∃ out, addExtraModUses env foldRes.1
          ((Lean.getExtraModUses env i).toList.map fun u => (u.module, u.isExported, u.isMeta)) = .ok out := by
        rw [hadd]
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact hall u hu
      obtain ⟨withExtra, hwe⟩ := hok
      refine ⟨(selfAvail.clampPhases withExtra, foldRes.2), ?_⟩
      change (match addExtraModUses env foldRes.1
          ((Lean.getExtraModUses env i).toList.map fun u => (u.module, u.isExported, u.isMeta)) with
        | Except.error e => Except.error e
        | Except.ok w => Except.ok (selfAvail.clampPhases w, foldRes.2)) = Except.ok (selfAvail.clampPhases withExtra, foldRes.2)
      rw [hwe]

theorem calcModuleNeeds_spec (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (hind : ∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c)
    (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (selfAvail : Needs) (i : Nat) (cache : Std.HashMap Name Bool)
    (hcache : ReservedCacheValid env cache)
    (modData : ModuleData) (hmd : env.header.moduleData[i]? = some modData)
    (needs : Needs) (cache' : Std.HashMap Name Bool)
    (h : calcModuleNeeds env indirectUses altOwners selfAvail i cache = .ok (needs, cache')) :
    ReservedCacheValid env cache' ∧
    (needsToSpec needs).Equiv ((needsToSpec selfAvail).clampPhases (RawModuleNeeds env (needsToSpec selfAvail) modData i)) := by
  unfold calcModuleNeeds at h
  simp only [hmd] at h
  let selfConsts := modData.constNames.foldl (init := ({} : Std.HashSet Name)) fun s n => s.insert n
  have hself : ∀ x, selfConsts.contains x = true ↔ x ∈ modData.constNames.toList := fun x => by
    simpa [selfConsts, ← Array.foldl_toList] using foldl_insert_hashSet modData.constNames.toList {} x
  have hcf := constantsFold_spec env indirectUses altOwners hind halt selfAvail modData selfConsts
    hself i modData.constants.toList {} cache hcache
  split at h
  · cases h
  · rename_i withExtra hadd
    cases h
    obtain ⟨he1, he2, he3, he4⟩ := addExtraModUses_spec env _ withExtra _ hadd
    rw [Array.foldl_toList] at hcf
    refine ⟨hcf.1, (needs_toSpec_clampPhases selfAvail withExtra).trans (CapSpec.Equiv.clampPhases (CapSpec.Equiv.refl _) ?_)⟩
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · refine (he1 j).trans ((or_congr (hcf.2.1 j) Iff.rfl).trans ?_)
      simp only [RawModuleNeeds, bitset_has_empty, Bool.false_eq_true, false_or, List.mem_map]
      exact or_congr Iff.rfl
        ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, idx, hidx, rfl⟩; exact ⟨u, hu, idx, hidx, rfl⟩,
         by rintro ⟨u, hu, idx, hidx, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, idx, hidx, rfl⟩⟩
    · refine (he2 j).trans ((or_congr (hcf.2.2.1 j) Iff.rfl).trans ?_)
      simp only [RawModuleNeeds, bitset_has_empty, Bool.false_eq_true, false_or, List.mem_map]
      exact or_congr Iff.rfl
        ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, he, idx, hidx, rfl⟩; exact ⟨u, hu, he, idx, hidx, rfl⟩,
         by rintro ⟨u, hu, he, idx, hidx, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, he, idx, hidx, rfl⟩⟩
    · refine (he3 j).trans ((hcf.2.2.2.1 j).trans ?_)
      simp [RawModuleNeeds, bitset_has_empty]
    · refine (he4 j).trans ((or_congr (hcf.2.2.2.2 j) Iff.rfl).trans ?_)
      simp only [RawModuleNeeds, bitset_has_empty, Bool.false_eq_true, false_or, List.mem_map]
      exact or_congr Iff.rfl
        ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, hm, idx, hidx, rfl⟩; exact ⟨u, hu, hm, idx, hidx, rfl⟩,
         by rintro ⟨u, hu, hm, idx, hidx, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, hm, idx, hidx, rfl⟩⟩

theorem addRevPreserveNeeds_zero (selfAvail : Needs) (revPreserve : Bitset) (needs : Needs)
    (hz : revPreserve.toNat = 0) :
    addRevPreserveNeeds selfAvail revPreserve needs = needs := by
  unfold addRevPreserveNeeds
  simp [hz]

theorem addRevPreserveNeeds_toSpec (env : Environment) (selfAvail needs : Needs) (revPreserve : Bitset)
    (hrev : ∀ j, revPreserve.has j = true ↔ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true) :
    (needsToSpec (addRevPreserveNeeds selfAvail revPreserve needs)).Equiv
      (CapSpec.addRevPreserve env (needsToSpec selfAvail) (needsToSpec needs)) := by
  unfold addRevPreserveNeeds
  by_cases hz : revPreserve.toNat = 0
  · have hbt : (revPreserve.toNat == 0) = true := beq_iff_eq.mpr hz
    simp only [hbt, ↓reduceIte]
    have hnone : ∀ j, ¬ (j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true) := fun j h => by
      have hr := (hrev j).mpr h
      unfold Bitset.has at hr
      rw [hz, Nat.zero_testBit] at hr
      cases hr
    refine ⟨fun j => ?_, fun _ => Iff.rfl, fun j => ?_, fun j => ?_⟩ <;>
      simp [CapSpec.addRevPreserve, needsToSpec, hnone j]
  · have hbf : (revPreserve.toNat == 0) = false := beq_false_of_ne hz
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun j => ?_, fun _ => Iff.rfl, fun j => ?_, fun j => ?_⟩ <;>
      simp [CapSpec.addRevPreserve, needsToSpec, bitset_has_union, bitset_has_inter, hrev j]

theorem addRevPreserveNeeds_preserves_covers (selfAvail needs : Needs) (revPreserve : Bitset)
    (hcov : selfAvail.covers needs = true) :
    selfAvail.covers (addRevPreserveNeeds selfAvail revPreserve needs) = true := by
  unfold addRevPreserveNeeds
  split
  · exact hcov
  · rw [needs_covers_iff] at hcov ⊢
    refine ⟨fun j hj => ?_, hcov.2.1, fun j hj => ?_, fun j hj => ?_⟩
    · simp only [needsToSpec, bitset_has_union, bitset_has_inter, Bool.or_eq_true, Bool.and_eq_true] at hj
      exact hj.elim (hcov.1 j) (·.1)
    · simp only [needsToSpec, bitset_has_union, bitset_has_inter, Bool.or_eq_true, Bool.and_eq_true] at hj
      exact hj.elim (hcov.2.2.1 j) (·.1)
    · simp only [needsToSpec, bitset_has_union, bitset_has_inter, Bool.or_eq_true, Bool.and_eq_true] at hj
      exact hj.elim (hcov.2.2.2 j) (·.1)

theorem collectImportCandidates_ok_iff (env : Environment) (transDeps : Array TransImps)
    (imps : List Import) :
    (∃ res, collectImportCandidates env transDeps imps = .ok res) ↔
      ∀ imp ∈ imps, ∃ j depTrans,
        env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
  induction imps with
  | nil => simp [collectImportCandidates]
  | cons imp rest ih =>
    unfold collectImportCandidates
    cases hj : env.getModuleIdx? imp.module with
    | none =>
      simp only [reduceCtorEq, exists_false, false_iff]
      intro hall
      obtain ⟨_, _, h, _⟩ := hall imp List.mem_cons_self
      rw [hj] at h; cases h
    | some j =>
      cases htd : transDeps[j.toNat]? with
      | none =>
        simp only [htd, reduceCtorEq, exists_false, false_iff]
        intro hall
        obtain ⟨_, _, h1, h2⟩ := hall imp List.mem_cons_self
        rw [hj] at h1; cases h1; rw [htd] at h2; cases h2
      | some depTrans =>
        simp only [htd]
        constructor
        · rintro ⟨res, h⟩ x hx
          cases hr : collectImportCandidates env transDeps rest with
          | error e => simp only [hr] at h; cases h
          | ok pair =>
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨j, depTrans, hj, htd⟩
            · exact ih.mp ⟨pair, hr⟩ x hx'
        · intro h
          obtain ⟨⟨b, cs⟩, hr⟩ := ih.mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
          simp only [hr]
          split <;> exact ⟨_, rfl⟩

theorem collectImportCandidates_preserves_init_and_importAll
    (env : Environment) (transDeps : Array TransImps) (imps : List Import)
    (baseAvail : Needs) (cands : List (Nat × Import × Needs))
    (h : collectImportCandidates env transDeps imps = .ok (baseAvail, cands)) :
    (∀ x ∈ cands, x.2.1.module ≠ `Init ∧ x.2.1.importAll = false) ∧
    (∀ imp ∈ imps, ∃ j depTrans,
      env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans ∧
      (imp.module = `Init ∨ imp.importAll = true →
        baseAvail.covers (importTransContrib imp j.toNat depTrans).toNeeds = true)) := by
  induction imps generalizing baseAvail cands with
  | nil =>
    unfold collectImportCandidates at h; cases h; simp
  | cons imp rest ih =>
    unfold collectImportCandidates at h
    cases hj : env.getModuleIdx? imp.module with
    | none => simp only [hj] at h; cases h
    | some j =>
      simp only [hj] at h
      cases htd : transDeps[j.toNat]? with
      | none => simp only [htd] at h; cases h
      | some depTrans =>
        simp only [htd] at h
        cases hr : collectImportCandidates env transDeps rest with
        | error e => simp only [hr] at h; cases h
        | ok pair =>
          simp only [hr] at h
          rcases pair with ⟨b, cs⟩
          obtain ⟨hcands, hrest⟩ := ih b cs hr
          by_cases hkeep : imp.module = `Init ∨ imp.importAll = true
          · have hbt : (imp.module == `Init || imp.importAll) = true := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hkeep
            simp only [hbt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hcands, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · refine ⟨j, depTrans, hj, htd, fun _ => ?_⟩
              rw [needs_covers_iff]
              exact (CapSpec.Equiv.covers_iff (needs_toSpec_unionAll b _) (CapSpec.Equiv.refl _)).mpr
                ⟨fun _ h' => .inr h', fun _ h' => .inr h', fun _ h' => .inr h', fun _ h' => .inr h'⟩
            · obtain ⟨jx, dx, hjx, hdx, hcovx⟩ := hrest x hx'
              refine ⟨jx, dx, hjx, hdx, fun hkx => ?_⟩
              have hc := (needs_covers_iff _ _).mp (hcovx hkx)
              rw [needs_covers_iff]
              exact (CapSpec.Equiv.covers_iff (needs_toSpec_unionAll b _) (CapSpec.Equiv.refl _)).mpr
                ⟨fun k hk => .inl (hc.1 k hk), fun k hk => .inl (hc.2.1 k hk),
                 fun k hk => .inl (hc.2.2.1 k hk), fun k hk => .inl (hc.2.2.2 k hk)⟩
          · have hni : imp.module ≠ `Init := fun he => hkeep (.inl he)
            have hna : imp.importAll = false := by
              cases ha : imp.importAll; rfl; exact absurd (.inr ha) hkeep
            have hbf : (imp.module == `Init || imp.importAll) = false := by
              simp [beq_false_of_ne hni, hna]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hni, hna⟩
              · exact hcands x hx'
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨j, depTrans, hj, htd, fun hk => absurd hk hkeep⟩
              · exact hrest x hx'

theorem collectImportCandidates_spec (env : Environment) (transDeps : Array TransImps)
    (hsz : transDeps.size = env.header.moduleData.size)
    (imps : List Import) (baseAvail : Needs) (cands : List (Nat × Import × Needs))
    (h : collectImportCandidates env transDeps imps = .ok (baseAvail, cands)) :
    ∃ baseSpec candSpecs,
      (needsToSpec baseAvail).Equiv baseSpec ∧
      CandSpecListEquiv (cands.map fun p => (p.1, p.2.1, needsToSpec p.2.2)) candSpecs ∧
      ImportCandidatesSpec env (fun k => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty)
        imps baseSpec candSpecs := by
  induction imps generalizing baseAvail cands with
  | nil =>
    unfold collectImportCandidates at h; cases h
    exact ⟨CapSpec.empty, [], needs_toSpec_empty, .nil, .nil⟩
  | cons imp rest ih =>
    unfold collectImportCandidates at h
    cases hj : env.getModuleIdx? imp.module with
    | none => simp only [hj] at h; cases h
    | some j =>
      simp only [hj] at h
      cases htd : transDeps[j.toNat]? with
      | none => simp only [htd] at h; cases h
      | some depTrans =>
        simp only [htd] at h
        have hlt : j.toNat < env.header.moduleData.size := by
          rw [← hsz]
          cases hlt' : Nat.decLt j.toNat transDeps.size with
          | isTrue ht => exact ht
          | isFalse hf => rw [Array.getElem?_eq_none (Nat.le_of_not_lt hf)] at htd; cases htd
        cases hr : collectImportCandidates env transDeps rest with
        | error e => simp only [hr] at h; cases h
        | ok pair =>
          simp only [hr] at h
          rcases pair with ⟨b, cs⟩
          obtain ⟨bs, css, hb, hcs, hspec⟩ := ih b cs hr
          have hcontrib : (needsToSpec (importTransContrib imp j.toNat depTrans).toNeeds).Equiv
              (TransSpec.importContrib imp j.toNat ((transDeps[j.toNat]?.map transImpsToSpec).getD TransSpec.empty)).toCap := by
            simp only [htd, Option.map_some, Option.getD_some]
            exact (transImps_toNeeds_toSpec _).trans (TransSpec.Equiv.toCap (importTransContrib_toSpec imp j.toNat depTrans))
          by_cases hkeep : imp.module = `Init ∨ imp.importAll = true
          · have hbt : (imp.module == `Init || imp.importAll) = true := by
              simpa [Bool.or_eq_true, beq_iff_eq] using hkeep
            simp only [hbt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, css, (needs_toSpec_unionAll _ _).trans (CapSpec.Equiv.union hb hcontrib), hcs,
              .keptBase hj hlt hkeep hspec⟩
          · have hni : imp.module ≠ `Init := fun he => hkeep (.inl he)
            have hna : imp.importAll = false := by
              cases ha : imp.importAll; rfl; exact absurd (.inr ha) hkeep
            have hbf : (imp.module == `Init || imp.importAll) = false := by
              simp [beq_false_of_ne hni, hna]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨bs, _, hb, .cons hcontrib hcs, .candidate hj hlt hni hna hspec⟩

theorem sortCands_map_toSpec (cands : List (Nat × Import × Needs)) :
    ((cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)).map (fun p => (p.1, needsToSpec p.2)) =
      sortCandSpecs (cands.map fun p => (p.1, p.2.1, needsToSpec p.2.2)) := by
  unfold sortCandSpecs
  have hms : (cands.mergeSort fun a b => b.1 ≤ a.1).map (fun p => (p.1, p.2.1, needsToSpec p.2.2)) =
      (cands.map fun p => (p.1, p.2.1, needsToSpec p.2.2)).mergeSort (fun a b => b.1 ≤ a.1) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  rw [← hms]
  simp [List.map_map, Function.comp_def]

theorem checkClaimedModules_spec (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (transDeps : Array TransImps) (revPreserve : Bitset)
    (claimed : List Name)
    (hsz : transDeps.size = env.header.moduleData.size)
    (hind : ∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c)
    (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (hrev : ∀ j, revPreserve.has j = true ↔ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true) :
    ∀ (idxs : List Nat) (cache : Std.HashMap Name Bool) (observed : List Regula.Closed.UnusedImport),
      (∀ i ∈ idxs, i < env.header.moduleData.size) →
      ReservedCacheValid env cache →
      ((∃ out, checkClaimedModules env indirectUses altOwners transDeps revPreserve (Regula.Closed.setOf claimed) cache observed idxs = .ok out) ↔
        ∀ i ∈ idxs,
          ∃ modName modData,
            env.header.moduleNames[i]? = some modName ∧
            env.header.moduleData[i]? = some modData ∧
            (modName ∈ claimed → modData.isModule = true →
              ∃ needs baseAvail cands dropped kept,
                ModuleNeedsSpec env (fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty) i needs ∧
                ImportCandidatesSpec env (fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty) modData.imports.toList baseAvail cands ∧
                (baseAvail.union (unionCapSpecs (sortCandSpecs cands))).Covers needs ∧
                GreedyDrops baseAvail needs [] (sortCandSpecs cands) dropped kept)) := by
  intro idxs
  induction idxs with
  | nil =>
    intro cache observed _ _
    simp [checkClaimedModules]
  | cons i rest ih =>
    intro cache observed hbounds hcache
    have hi : i < env.header.moduleData.size := hbounds i List.mem_cons_self
    have hrestB : ∀ k ∈ rest, k < env.header.moduleData.size := fun k hk => hbounds k (List.mem_cons_of_mem _ hk)
    let trans := fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty
    unfold checkClaimedModules
    cases hmn : env.header.moduleNames[i]? with
    | none =>
      simp only [reduceCtorEq, exists_false, false_iff]
      intro hall
      obtain ⟨_, _, h, _⟩ := hall i List.mem_cons_self
      rw [hmn] at h; cases h
    | some modName =>
      cases hmd : env.header.moduleData[i]? with
      | none =>
        simp only [reduceCtorEq, exists_false, false_iff]
        intro hall
        obtain ⟨_, _, _, h, _⟩ := hall i List.mem_cons_self
        rw [hmd] at h; cases h
      | some modData =>
        cases htd : transDeps[i]? with
        | none =>
          have hlt : i < transDeps.size := hsz.symm ▸ hi
          rw [Array.getElem?_eq_getElem hlt] at htd; cases htd
        | some selfTrans =>
          dsimp only
          by_cases hskip : modName ∉ claimed ∨ modData.isModule = false
          · have hbt : (!(Regula.Closed.setOf claimed).contains modName || !modData.isModule) = true := by
              rcases hskip with hnc | hnm
              · have hcf : (Regula.Closed.setOf claimed).contains modName = false := by
                  cases h0 : (Regula.Closed.setOf claimed).contains modName
                  · rfl
                  · exact absurd ((Regula.Closed.mem_setOf claimed modName).mp h0) hnc
                simp [hcf]
              · simp [hnm]
            simp only [hbt, ↓reduceIte]
            rw [ih cache observed hrestB hcache]
            constructor
            · intro h k hk
              rcases List.mem_cons.mp hk with rfl | hk'
              · refine ⟨modName, modData, hmn, hmd, fun hmc hmod => ?_⟩
                rcases hskip with hnc | hnm
                · exact absurd hmc hnc
                · rw [hnm] at hmod; cases hmod
              · exact h k hk'
            · intro h k hk
              exact h k (List.mem_cons_of_mem _ hk)
          · have hmc : modName ∈ claimed := Classical.byContradiction fun hnc => hskip (.inl hnc)
            have hmod : modData.isModule = true := by
              cases hm0 : modData.isModule
              · exact absurd (.inr hm0) hskip
              · rfl
            have hbf : (!(Regula.Closed.setOf claimed).contains modName || !modData.isModule) = false := by
              simp [(Regula.Closed.mem_setOf claimed modName).mpr hmc, hmod]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            cases hcn : calcModuleNeeds env indirectUses altOwners selfTrans.toNeeds i cache with
            | error e =>
              simp only [reduceCtorEq, exists_false, false_iff]
              intro hall
              obtain ⟨mn', md', hmn', hmd', hbody⟩ := hall i List.mem_cons_self
              rw [hmn] at hmn'; cases hmn'; rw [hmd] at hmd'; cases hmd'
              obtain ⟨_, _, _, _, _, ⟨md'', hmd'', hextra, _⟩, _⟩ := hbody hmc hmod
              have hok := (calcModuleNeeds_ok_iff env indirectUses altOwners selfTrans.toNeeds i cache).mpr
                ⟨⟨modData, hmd⟩, hextra⟩
              obtain ⟨_, hok'⟩ := hok
              rw [hcn] at hok'; cases hok'
            | ok pair =>
              rcases pair with ⟨rawNeeds, cache1⟩
              obtain ⟨hcache1, hrawSpec⟩ :=
                calcModuleNeeds_spec env indirectUses altOwners hind halt selfTrans.toNeeds i cache hcache
                  modData hmd rawNeeds cache1 hcn
              have hneedSpec : ModuleNeedsSpec env trans i (needsToSpec (addRevPreserveNeeds selfTrans.toNeeds revPreserve rawNeeds)) := by
                refine ⟨modData, hmd, ?_, ?_⟩
                · exact ((calcModuleNeeds_ok_iff env indirectUses altOwners selfTrans.toNeeds i cache).mp
                    ⟨(rawNeeds, cache1), hcn⟩).2
                · have hts : (trans i).toCap.Equiv (needsToSpec selfTrans.toNeeds) := by
                    simp only [trans, htd, Option.map_some, Option.getD_some]
                    exact (transImps_toNeeds_toSpec selfTrans).symm
                  exact (addRevPreserveNeeds_toSpec env selfTrans.toNeeds rawNeeds revPreserve hrev).trans
                    (CapSpec.Equiv.addRevPreserve hts.symm
                      (hrawSpec.trans (CapSpec.Equiv.clampPhases hts.symm (RawModuleNeeds.congr hts.symm modData i))))
              cases hci : collectImportCandidates env transDeps modData.imports.toList with
              | error e =>
                simp only [reduceCtorEq, exists_false, false_iff]
                intro hall
                obtain ⟨mn', md', hmn', hmd', hbody⟩ := hall i List.mem_cons_self
                rw [hmn] at hmn'; cases hmn'; rw [hmd] at hmd'; cases hmd'
                obtain ⟨_, _, _, _, _, _, hics, _⟩ := hbody hmc hmod
                have hallImps : ∀ imp ∈ modData.imports.toList, ∃ j depTrans,
                    env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
                  have aux : ∀ {imps b cs}, ImportCandidatesSpec env trans imps b cs →
                      ∀ imp ∈ imps, ∃ j depTrans, env.getModuleIdx? imp.module = some j ∧ transDeps[j.toNat]? = some depTrans := by
                    intro imps b cs hics'
                    induction hics' with
                    | nil => simp
                    | keptBase hj hlt _ _ ihi =>
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · have hlt' : _ < transDeps.size := hsz.symm ▸ hlt
                        exact ⟨_, transDeps[_]'hlt', hj, Array.getElem?_eq_getElem hlt'⟩
                      · exact ihi x hx'
                    | candidate hj hlt _ _ _ ihi =>
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx'
                      · have hlt' : _ < transDeps.size := hsz.symm ▸ hlt
                        exact ⟨_, transDeps[_]'hlt', hj, Array.getElem?_eq_getElem hlt'⟩
                      · exact ihi x hx'
                  exact aux hics
                obtain ⟨_, hok⟩ := (collectImportCandidates_ok_iff env transDeps modData.imports.toList).mpr hallImps
                rw [hci] at hok; cases hok
              | ok candPair =>
                rcases candPair with ⟨baseAvail, cands⟩
                obtain ⟨baseSpec, candSpecs, hbaseEq, hcandEq, hcandSpec⟩ :=
                  collectImportCandidates_spec env transDeps hsz modData.imports.toList baseAvail cands hci
                let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
                let needs := addRevPreserveNeeds selfTrans.toNeeds revPreserve rawNeeds
                have hcandAvail :
                    (match withSuffixUnions sortedCands with | [] => {} | (_, c, after) :: _ => c.unionAll after) =
                      unionContribs sortedCands := withSuffixUnions_head_union sortedCands
                have hsortEq : CapListEquiv (sortedCands.map fun p => (p.1, needsToSpec p.2)) (sortCandSpecs candSpecs) := by
                  have h1 : sortedCands.map (fun p => (p.1, needsToSpec p.2)) =
                      sortCandSpecs (cands.map fun p => (p.1, p.2.1, needsToSpec p.2.2)) := sortCands_map_toSpec cands
                  rw [h1]
                  exact hcandEq.sortCandSpecs
                have hcovIff : (baseAvail.unionAll (unionContribs sortedCands)).covers needs = true ↔
                    (baseSpec.union (unionCapSpecs (sortCandSpecs candSpecs))).Covers (needsToSpec needs) := by
                  rw [needs_covers_iff]
                  exact CapSpec.Equiv.covers_iff
                    ((needs_toSpec_unionAll _ _).trans
                      (CapSpec.Equiv.union hbaseEq ((unionContribs_toSpec sortedCands).trans hsortEq.unionCapSpecs)))
                    (CapSpec.Equiv.refl _)
                dsimp only
                change (∃ out, (if !(baseAvail.unionAll (match withSuffixUnions sortedCands with | [] => {} | (_, c, after) :: _ => c.unionAll after)).covers needs then _ else _) = Except.ok out) ↔ _
                rw [withSuffixUnions_head_union]
                by_cases hcov : (baseAvail.unionAll (unionContribs sortedCands)).covers needs = true
                · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [ih cache1 _ hrestB hcache1]
                  constructor
                  · intro h k hk
                    rcases List.mem_cons.mp hk with rfl | hk'
                    · refine ⟨modName, modData, hmn, hmd, fun _ _ => ?_⟩
                      have hgd := greedyRedundantSplit_spec baseAvail needs sortedCands
                      obtain ⟨kept2, _, hgd2⟩ := GreedyDrops.congr hbaseEq (CapSpec.Equiv.refl _) .nil hsortEq hgd
                      exact ⟨(needsToSpec needs), baseSpec, candSpecs, (greedyRedundantSplit baseAvail needs sortedCands).1, kept2,
                        hneedSpec, hcandSpec, hcovIff.mp hcov, hgd2⟩
                    · exact h k hk'
                  · intro h k hk
                    exact h k (List.mem_cons_of_mem _ hk)
                · have hcf : (baseAvail.unionAll (unionContribs sortedCands)).covers needs = false := by
                    cases h0 : (baseAvail.unionAll (unionContribs sortedCands)).covers needs
                    · rfl
                    · exact absurd h0 hcov
                  simp only [hcf, Bool.not_false, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
                  intro hall
                  obtain ⟨mn', md', hmn', hmd', hbody⟩ := hall i List.mem_cons_self
                  rw [hmn] at hmn'; cases hmn'; rw [hmd] at hmd'; cases hmd'
                  obtain ⟨n', b', cs', _, _, ⟨md'', hmd'', _, hnEq⟩, hics', hcov', _⟩ := hbody hmc hmod
                  rw [hmd] at hmd''; cases hmd''
                  obtain ⟨hbEq', hcsEq'⟩ := ImportCandidatesSpec.unique (fun _ _ => TransSpec.Equiv.refl _) hcandSpec hics'
                  have hnEq2 : (needsToSpec needs).Equiv n' := by
                    obtain ⟨_, hmd0, _, hns⟩ := hneedSpec
                    rw [hmd] at hmd0; cases hmd0
                    exact hns.trans hnEq.symm
                  have hcov2 : (baseSpec.union (unionCapSpecs (sortCandSpecs candSpecs))).Covers (needsToSpec needs) :=
                    (CapSpec.Equiv.covers_iff
                      (CapSpec.Equiv.union hbEq' hcsEq'.sortCandSpecs.unionCapSpecs) hnEq2).mpr hcov'
                  exact hcov (hcovIff.mpr hcov2)

theorem checkClaimedModules_mem (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (altOwners : Std.HashMap Name (Array Nat))
    (transDeps : Array TransImps) (revPreserve : Bitset)
    (claimed : List Name)
    (hsz : transDeps.size = env.header.moduleData.size)
    (hind : ∀ c, (indirectUses.getD c #[]).toList.map (·.toNat) = indirectUsesSpec env c)
    (halt : ∀ c, (altOwners.getD c #[]).toList = altOwnersSpec env c)
    (hrev : ∀ j, revPreserve.has j = true ↔ j < env.header.moduleData.size ∧ Lean.isExtraRevModUse env j = true) :
    ∀ (idxs : List Nat) (cache : Std.HashMap Name Bool)
      (observed out : List Regula.Closed.UnusedImport),
      (∀ i ∈ idxs, i < env.header.moduleData.size) →
      ReservedCacheValid env cache →
      checkClaimedModules env indirectUses altOwners transDeps revPreserve (Regula.Closed.setOf claimed) cache observed idxs = .ok out →
      ∀ entry, entry ∈ out ↔
        entry ∈ observed ∨
        ∃ i ∈ idxs, ∃ modData needs baseAvail cands dropped kept u,
          env.header.moduleNames[i]? = some entry.module ∧
          env.header.moduleData[i]? = some modData ∧
          entry.module ∈ claimed ∧
          modData.isModule = true ∧
          ModuleNeedsSpec env (fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty) i needs ∧
          ImportCandidatesSpec env (fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty) modData.imports.toList baseAvail cands ∧
          GreedyDrops baseAvail needs [] (sortCandSpecs cands) dropped kept ∧
          u ∈ dropped ∧
          entry = { module := entry.module, imported := u.module, isExported := u.isExported, isMeta := u.isMeta } := by
  intro idxs
  induction idxs with
  | nil =>
    intro cache observed out _ _ h entry
    unfold checkClaimedModules at h; cases h; simp
  | cons i rest ih =>
    intro cache observed out hbounds hcache h entry
    have hi : i < env.header.moduleData.size := hbounds i List.mem_cons_self
    have hrestB : ∀ k ∈ rest, k < env.header.moduleData.size := fun k hk => hbounds k (List.mem_cons_of_mem _ hk)
    let trans := fun (k : Nat) => (transDeps[k]?.map transImpsToSpec).getD TransSpec.empty
    unfold checkClaimedModules at h
    cases hmn : env.header.moduleNames[i]? with
    | none => simp only [hmn] at h; cases h
    | some modName =>
      simp only [hmn] at h
      cases hmd : env.header.moduleData[i]? with
      | none => simp only [hmd] at h; cases h
      | some modData =>
        simp only [hmd] at h
        cases htd : transDeps[i]? with
        | none => simp only [htd] at h; cases h
        | some selfTrans =>
          simp only [htd] at h
          by_cases hskip : modName ∉ claimed ∨ modData.isModule = false
          · have hbt : (!(Regula.Closed.setOf claimed).contains modName || !modData.isModule) = true := by
              rcases hskip with hnc | hnm
              · have hcf : (Regula.Closed.setOf claimed).contains modName = false := by
                  cases h0 : (Regula.Closed.setOf claimed).contains modName; rfl
                  exact absurd ((Regula.Closed.mem_setOf claimed modName).mp h0) hnc
                simp [hcf]
              · simp [hnm]
            simp only [hbt, ↓reduceIte] at h
            rw [ih cache observed out hrestB hcache h entry]
            simp only [List.mem_cons]
            constructor
            · rintro (ho | ⟨k, hk, hrest⟩); exact .inl ho; exact .inr ⟨k, .inr hk, hrest⟩
            · rintro (ho | ⟨k, rfl | hk, md', n', b', cs', dr', kp', u, hmn', hmd', hmc', hmod', hrest⟩)
              · exact .inl ho
              · rw [hmn] at hmn'; cases hmn'; rw [hmd] at hmd'; cases hmd'
                rcases hskip with hnc | hnm
                · exact absurd hmc' hnc
                · rw [hnm] at hmod'; cases hmod'
              · exact .inr ⟨k, hk, md', n', b', cs', dr', kp', u, hmn', hmd', hmc', hmod', hrest⟩
          · have hmc : modName ∈ claimed := Classical.byContradiction fun hnc => hskip (.inl hnc)
            have hmod : modData.isModule = true := by
              cases hm0 : modData.isModule; exact absurd (.inr hm0) hskip; rfl
            have hbf : (!(Regula.Closed.setOf claimed).contains modName || !modData.isModule) = false := by
              simp [(Regula.Closed.mem_setOf claimed modName).mpr hmc, hmod]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
            cases hcn : calcModuleNeeds env indirectUses altOwners selfTrans.toNeeds i cache with
            | error e => simp only [hcn] at h; cases h
            | ok pair =>
              simp only [hcn] at h
              rcases pair with ⟨rawNeeds, cache1⟩
              obtain ⟨hcache1, hrawSpec⟩ :=
                calcModuleNeeds_spec env indirectUses altOwners hind halt selfTrans.toNeeds i cache hcache
                  modData hmd rawNeeds cache1 hcn
              have hneedSpec : ModuleNeedsSpec env trans i (needsToSpec (addRevPreserveNeeds selfTrans.toNeeds revPreserve rawNeeds)) := by
                refine ⟨modData, hmd, ((calcModuleNeeds_ok_iff env indirectUses altOwners selfTrans.toNeeds i cache).mp
                  ⟨(rawNeeds, cache1), hcn⟩).2, ?_⟩
                have hts : (trans i).toCap.Equiv (needsToSpec selfTrans.toNeeds) := by
                  simp only [trans, htd, Option.map_some, Option.getD_some]
                  exact (transImps_toNeeds_toSpec selfTrans).symm
                exact (addRevPreserveNeeds_toSpec env selfTrans.toNeeds rawNeeds revPreserve hrev).trans
                  (CapSpec.Equiv.addRevPreserve hts.symm
                    (hrawSpec.trans (CapSpec.Equiv.clampPhases hts.symm (RawModuleNeeds.congr hts.symm modData i))))
              cases hci : collectImportCandidates env transDeps modData.imports.toList with
              | error e => simp only [hci] at h; cases h
              | ok candPair =>
                simp only [hci] at h
                rcases candPair with ⟨baseAvail, cands⟩
                obtain ⟨baseSpec, candSpecs, hbaseEq, hcandEq, hcandSpec⟩ :=
                  collectImportCandidates_spec env transDeps hsz modData.imports.toList baseAvail cands hci
                let sortedCands := (cands.mergeSort fun a b => b.1 ≤ a.1).map fun p => (p.2.1, p.2.2)
                let needs := addRevPreserveNeeds selfTrans.toNeeds revPreserve rawNeeds
                have hsortEq : CapListEquiv (sortedCands.map fun p => (p.1, needsToSpec p.2)) (sortCandSpecs candSpecs) := by
                  rw [sortCands_map_toSpec cands]
                  exact hcandEq.sortCandSpecs
                dsimp only at h
                change (if !(baseAvail.unionAll (match withSuffixUnions sortedCands with | [] => {} | (_, c, after) :: _ => c.unionAll after)).covers needs then _ else _) = Except.ok out at h
                rw [withSuffixUnions_head_union] at h
                by_cases hcov : (baseAvail.unionAll (unionContribs sortedCands)).covers needs = true
                · simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  have hgd := greedyRedundantSplit_spec baseAvail needs sortedCands
                  obtain ⟨kept2, _, hgd2⟩ := GreedyDrops.congr hbaseEq (CapSpec.Equiv.refl _) .nil hsortEq hgd
                  have hredEq : (greedyRedundantLoop needs baseAvail [] [] (withSuffixUnions sortedCands)).1 =
                      (greedyRedundantSplit baseAvail needs sortedCands).1 := rfl
                  rw [hredEq] at h
                  rw [ih cache1 _ out hrestB hcache1 h entry]
                  simp only [List.mem_append, List.mem_map, List.mem_cons]
                  constructor
                  · rintro ((ho | ⟨u, hu, rfl⟩) | ⟨k, hk, hrest⟩)
                    · exact .inl ho
                    · exact .inr ⟨i, .inl rfl, modData, (needsToSpec needs), baseSpec, candSpecs,
                        (greedyRedundantSplit baseAvail needs sortedCands).1, kept2, u,
                        hmn, hmd, hmc, hmod, hneedSpec, hcandSpec, hgd2, hu, rfl⟩
                    · exact .inr ⟨k, .inr hk, hrest⟩
                  · rintro (ho | ⟨k, rfl | hk, md', n', b', cs', dr', kp', u, hmn', hmd', hmc', hmod', hns', hics', hgd', hu, heq⟩)
                    · exact .inl (.inl ho)
                    · rw [hmn] at hmn'; cases hmn'; rw [hmd] at hmd'; cases hmd'
                      obtain ⟨hbEq', hcsEq'⟩ := ImportCandidatesSpec.unique (fun _ _ => TransSpec.Equiv.refl _) hcandSpec hics'
                      have hnEq : (needsToSpec needs).Equiv n' := by
                        obtain ⟨_, hmd0, _, hns0⟩ := hneedSpec
                        obtain ⟨_, hmd1, _, hns1⟩ := hns'
                        rw [hmd] at hmd0 hmd1; cases hmd0; cases hmd1
                        exact hns0.trans hns1.symm
                      obtain ⟨hdEq, _⟩ := GreedyDrops.unique hbEq' hnEq .nil hcsEq'.sortCandSpecs hgd2 hgd'
                      rw [← hdEq] at hu
                      exact .inl (.inr ⟨u, hu, heq.symm⟩)
                    · exact .inr ⟨k, hk, md', n', b', cs', dr', kp', u, hmn', hmd', hmc', hmod', hns', hics', hgd', hu, heq⟩
                · have hcf : (baseAvail.unionAll (unionContribs sortedCands)).covers needs = false := by
                    cases h0 : (baseAvail.unionAll (unionContribs sortedCands)).covers needs
                    · rfl
                    · exact absurd h0 hcov
                  simp only [hcf, Bool.not_false, ↓reduceIte] at h
                  cases h

theorem collectUnusedImports_preserves_init_and_importAll (env : Environment) (claimed : List Name)
    (unused : List Regula.Closed.UnusedImport)
    (h : collectUnusedImports env claimed = .ok unused) :
    ∀ u ∈ unused,
      u.imported ≠ `Init ∧
      ∃ (i : Nat) (modData : ModuleData) (imp : Import),
        env.header.moduleNames[i]? = some u.module ∧
        env.header.moduleData[i]? = some modData ∧
        modData.isModule = true ∧
        u.module ∈ claimed ∧
        imp ∈ modData.imports.toList ∧
        imp.module = u.imported ∧
        imp.isExported = u.isExported ∧
        imp.isMeta = u.isMeta ∧
        imp.importAll = false := by
  unfold collectUnusedImports at h
  cases hct : collectTransDeps env with
  | error e => simp only [hct] at h; cases h
  | ok tuple =>
    simp only [hct] at h
    rcases tuple with ⟨ind, alt, td, rev⟩
    obtain ⟨hsz, _, hind, halt, hrev⟩ := collectTransDeps_ok env ind alt td rev hct
    intro u hu
    have hmem := (checkClaimedModules_mem env ind alt td rev claimed hsz hind halt hrev
      (List.range env.header.moduleData.size) {} [] unused
      (fun _ hi => List.mem_range.mp hi) (reservedCacheValid_empty env) h u).mp hu
    rcases hmem with hnil | ⟨i, _, modData, _, baseAvail, cands, dropped, _, imp, hmn, hmd, hmc, hmod, _, hics, hgd, himpD, heq⟩
    · cases hnil
    · have himpM := GreedyDrops.dropped_mem hgd imp himpD
      unfold sortCandSpecs at himpM
      rw [List.mem_map] at himpM
      obtain ⟨p, hpM, rfl⟩ := himpM
      obtain ⟨q, hqM, hqp⟩ := List.mem_map.mp hpM
      have hqC : q ∈ cands := (List.mergeSort_perm cands (fun a b => b.1 ≤ a.1)).subset hqM
      have aux : ∀ {imps b cs}, ImportCandidatesSpec env (fun (k : Nat) => (td[k]?.map transImpsToSpec).getD TransSpec.empty) imps b cs →
          ∀ x ∈ cs, x.2.1 ∈ imps ∧ x.2.1.module ≠ `Init ∧ x.2.1.importAll = false := by
        intro imps b cs hics'
        induction hics' with
        | nil => simp
        | keptBase _ _ _ _ ih' =>
          intro x hx
          obtain ⟨hm, h1, h2⟩ := ih' x hx
          exact ⟨List.mem_cons_of_mem _ hm, h1, h2⟩
        | candidate _ _ hni hna _ ih' =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨List.mem_cons_self, hni, hna⟩
          · obtain ⟨hm, h1, h2⟩ := ih' x hx'
            exact ⟨List.mem_cons_of_mem _ hm, h1, h2⟩
      obtain ⟨himpIn, hni, hna⟩ := aux hics q hqC
      have hp1 : p.1 = q.2.1 := (congrArg Prod.fst hqp).symm
      rw [hp1] at heq
      have h1 : u.imported = q.2.1.module := congrArg Regula.Closed.UnusedImport.imported heq
      have h2 : u.isExported = q.2.1.isExported := congrArg Regula.Closed.UnusedImport.isExported heq
      have h3 : u.isMeta = q.2.1.isMeta := congrArg Regula.Closed.UnusedImport.isMeta heq
      exact ⟨h1 ▸ hni, i, modData, q.2.1, hmn, hmd, hmod, hmc, himpIn, h1.symm, h2.symm, h3.symm, hna⟩

theorem envUnusedClean_iff (env : Environment) (claimed : List Name)
    (allow : List Regula.Closed.AllowEntry) :
    (∃ unused, collectUnusedImports env claimed = .ok unused ∧
      ∀ m imp,
        (m ∈ claimed ∧ ModuleIsModuleFile env m ∧ ∃ u ∈ unused, u.module = m ∧ u.imported = imp) ↔
          (∃ a ∈ allow, a.rule = .rg3010 ∧ a.module = m ∧ a.imported = imp)) ↔
    EnvUnusedCleanSpec env (· ∈ claimed) allow := by
  constructor
  · rintro ⟨unused, h, hiff⟩
    unfold collectUnusedImports at h
    cases hct : collectTransDeps env with
    | error e => simp only [hct] at h; cases h
    | ok tuple =>
      simp only [hct] at h
      rcases tuple with ⟨ind, alt, td, rev⟩
      obtain ⟨hsz, hwf, hind, halt, hrev⟩ := collectTransDeps_ok env ind alt td rev hct
      let trans := fun (k : Nat) => (td[k]?.map transImpsToSpec).getD TransSpec.empty
      have hchk := (checkClaimedModules_spec env ind alt td rev claimed hsz hind halt hrev
        (List.range env.header.moduleData.size) {} []
        (fun _ hi => List.mem_range.mp hi) (reservedCacheValid_empty env)).mp ⟨unused, h⟩
      have hmem := checkClaimedModules_mem env ind alt td rev claimed hsz hind halt hrev
        (List.range env.header.moduleData.size) {} [] unused
        (fun _ hi => List.mem_range.mp hi) (reservedCacheValid_empty env) h
      refine ⟨trans, hwf, fun i hi => hchk i (List.mem_range.mpr hi), fun m imp => ?_⟩
      rw [← hiff m imp]
      refine and_congr_right fun hmc => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨i, modData, needs, baseAvail, cands, dropped, kept, u, hi, hmn, hmd, hmod, hns, hics, hgd, hu, rfl⟩
        let entry : Regula.Closed.UnusedImport :=
          { module := m, imported := u.module, isExported := u.isExported, isMeta := u.isMeta }
        exact ⟨entry, (hmem entry).mpr (.inr ⟨i, List.mem_range.mpr hi, modData, needs, baseAvail, cands, dropped, kept, u,
          hmn, hmd, hmc, hmod, hns, hics, hgd, hu, rfl⟩), rfl, rfl⟩
      · rintro ⟨entry, hen, rfl, rfl⟩
        rcases (hmem entry).mp hen with hnil | ⟨i, hi, modData, needs, baseAvail, cands, dropped, kept, u, hmn, hmd, _, hmod, hns, hics, hgd, hu, heq⟩
        · cases hnil
        · exact ⟨i, modData, needs, baseAvail, cands, dropped, kept, u, List.mem_range.mp hi,
            hmn, hmd, hmod, hns, hics, hgd, hu, by rw [heq]⟩
  · rintro ⟨trans, hwf, hmods, hiff⟩
    obtain ⟨⟨ind, alt, td, rev⟩, hct⟩ := (collectTransDeps_ok_iff env).mpr ⟨trans, hwf⟩
    obtain ⟨hsz, hwf2, hind, halt, hrev⟩ := collectTransDeps_ok env ind alt td rev hct
    let trans2 := fun (k : Nat) => (td[k]?.map transImpsToSpec).getD TransSpec.empty
    have htEq : ∀ k < env.header.moduleData.size, (trans k).Equiv (trans2 k) :=
      envImportsWellFormed_unique hwf hwf2
    have hchkCond : ∀ i ∈ List.range env.header.moduleData.size,
        ∃ modName modData,
          env.header.moduleNames[i]? = some modName ∧
          env.header.moduleData[i]? = some modData ∧
          (modName ∈ claimed → modData.isModule = true →
            ∃ needs baseAvail cands dropped kept,
              ModuleNeedsSpec env trans2 i needs ∧
              ImportCandidatesSpec env trans2 modData.imports.toList baseAvail cands ∧
              (baseAvail.union (unionCapSpecs (sortCandSpecs cands))).Covers needs ∧
              GreedyDrops baseAvail needs [] (sortCandSpecs cands) dropped kept) := by
      intro i hi
      have hlt := List.mem_range.mp hi
      obtain ⟨modName, modData, hmn, hmd, hbody⟩ := hmods i hlt
      refine ⟨modName, modData, hmn, hmd, fun hmc hmod => ?_⟩
      obtain ⟨needs, baseAvail, cands, dropped, kept, ⟨md0, hmd0, hextra, hns⟩, hics, hcov, hgd⟩ := hbody hmc hmod
      rw [hmd] at hmd0; cases hmd0
      have hcapEq : (trans i).toCap.Equiv (trans2 i).toCap := TransSpec.Equiv.toCap (htEq i hlt)
      have hns2 : ModuleNeedsSpec env trans2 i needs :=
        ⟨modData, hmd, hextra, hns.trans (CapSpec.Equiv.addRevPreserve hcapEq
          (CapSpec.Equiv.clampPhases hcapEq (RawModuleNeeds.congr hcapEq modData i)))⟩
      have hics2 : ∃ b2 cs2, baseAvail.Equiv b2 ∧ CandSpecListEquiv cands cs2 ∧
          ImportCandidatesSpec env trans2 modData.imports.toList b2 cs2 := by
        have aux : ∀ {imps b cs}, ImportCandidatesSpec env trans imps b cs →
            ∃ b2 cs2, b.Equiv b2 ∧ CandSpecListEquiv cs cs2 ∧ ImportCandidatesSpec env trans2 imps b2 cs2 := by
          intro imps b cs h'
          induction h' with
          | nil => exact ⟨CapSpec.empty, [], CapSpec.Equiv.refl _, .nil, .nil⟩
          | keptBase hj hlt' hor _ ihi =>
            obtain ⟨b2, cs2, hb2, hcs2, hs2⟩ := ihi
            exact ⟨_, cs2, CapSpec.Equiv.union hb2
              (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt'))), hcs2,
              .keptBase hj hlt' hor hs2⟩
          | candidate hj hlt' hni hna _ ihi =>
            obtain ⟨b2, cs2, hb2, hcs2, hs2⟩ := ihi
            exact ⟨b2, _, hb2, .cons
              (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt'))) hcs2,
              .candidate hj hlt' hni hna hs2⟩
        exact aux hics
      obtain ⟨b2, cs2, hb2, hcs2, hspec2⟩ := hics2
      have hcov2 : (b2.union (unionCapSpecs (sortCandSpecs cs2))).Covers needs :=
        (CapSpec.Equiv.covers_iff (CapSpec.Equiv.union hb2 hcs2.sortCandSpecs.unionCapSpecs)
          (CapSpec.Equiv.refl _)).mp hcov
      obtain ⟨kept2, _, hgd2⟩ := GreedyDrops.congr hb2 (CapSpec.Equiv.refl _) .nil hcs2.sortCandSpecs hgd
      exact ⟨needs, b2, cs2, dropped, kept2, hns2, hspec2, hcov2, hgd2⟩
    obtain ⟨unused, hok⟩ := (checkClaimedModules_spec env ind alt td rev claimed hsz hind halt hrev
      (List.range env.header.moduleData.size) {} []
      (fun _ hi => List.mem_range.mp hi) (reservedCacheValid_empty env)).mpr hchkCond
    have hmem := checkClaimedModules_mem env ind alt td rev claimed hsz hind halt hrev
      (List.range env.header.moduleData.size) {} [] unused
      (fun _ hi => List.mem_range.mp hi) (reservedCacheValid_empty env) hok
    refine ⟨unused, by unfold collectUnusedImports; rw [hct]; exact hok, fun m imp => ?_⟩
    rw [← hiff m imp]
    refine and_congr_right fun hmc => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨entry, hen, rfl, rfl⟩
      rcases (hmem entry).mp hen with hnil | ⟨i, hi, modData, needs, b2, cs2, dropped, kept, u, hmn, hmd, _, hmod, ⟨md0, hmd0, hextra, hns2⟩, hics2, hgd2, hu, heq⟩
      · cases hnil
      · have hlt := List.mem_range.mp hi
        rw [hmd] at hmd0; cases hmd0
        have hcapEq : (trans2 i).toCap.Equiv (trans i).toCap := (TransSpec.Equiv.toCap (htEq i hlt)).symm
        have hns1 : ModuleNeedsSpec env trans i needs :=
          ⟨modData, hmd, hextra, hns2.trans (CapSpec.Equiv.addRevPreserve hcapEq
            (CapSpec.Equiv.clampPhases hcapEq (RawModuleNeeds.congr hcapEq modData i)))⟩
        have hics1 : ∃ b1 cs1, b2.Equiv b1 ∧ CandSpecListEquiv cs2 cs1 ∧
            ImportCandidatesSpec env trans modData.imports.toList b1 cs1 := by
          have aux : ∀ {imps b cs}, ImportCandidatesSpec env trans2 imps b cs →
              ∃ b1 cs1, b.Equiv b1 ∧ CandSpecListEquiv cs cs1 ∧ ImportCandidatesSpec env trans imps b1 cs1 := by
            intro imps b cs h'
            induction h' with
            | nil => exact ⟨CapSpec.empty, [], CapSpec.Equiv.refl _, .nil, .nil⟩
            | keptBase hj hlt' hor _ ihi =>
              obtain ⟨b1, cs1, hb1, hcs1, hs1⟩ := ihi
              exact ⟨_, cs1, CapSpec.Equiv.union hb1
                (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt').symm)), hcs1,
                .keptBase hj hlt' hor hs1⟩
            | candidate hj hlt' hni hna _ ihi =>
              obtain ⟨b1, cs1, hb1, hcs1, hs1⟩ := ihi
              exact ⟨b1, _, hb1, .cons
                (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt').symm)) hcs1,
                .candidate hj hlt' hni hna hs1⟩
          exact aux hics2
        obtain ⟨b1, cs1, hb1, hcs1, hspec1⟩ := hics1
        obtain ⟨kept1, _, hgd1⟩ := GreedyDrops.congr hb1 (CapSpec.Equiv.refl _) .nil hcs1.sortCandSpecs hgd2
        exact ⟨i, modData, needs, b1, cs1, dropped, kept1, u, hlt, hmn, hmd, hmod, hns1, hspec1, hgd1, hu, by rw [heq]⟩
    · rintro ⟨i, modData, needs, b1, cs1, dropped, kept, u, hi, hmn, hmd, hmod, ⟨md0, hmd0, hextra, hns1⟩, hics1, hgd1, hu, rfl⟩
      rw [hmd] at hmd0; cases hmd0
      have hcapEq : (trans i).toCap.Equiv (trans2 i).toCap := TransSpec.Equiv.toCap (htEq i hi)
      have hns2 : ModuleNeedsSpec env trans2 i needs :=
        ⟨modData, hmd, hextra, hns1.trans (CapSpec.Equiv.addRevPreserve hcapEq
          (CapSpec.Equiv.clampPhases hcapEq (RawModuleNeeds.congr hcapEq modData i)))⟩
      have hics2 : ∃ b2 cs2, b1.Equiv b2 ∧ CandSpecListEquiv cs1 cs2 ∧
          ImportCandidatesSpec env trans2 modData.imports.toList b2 cs2 := by
        have aux : ∀ {imps b cs}, ImportCandidatesSpec env trans imps b cs →
            ∃ b2 cs2, b.Equiv b2 ∧ CandSpecListEquiv cs cs2 ∧ ImportCandidatesSpec env trans2 imps b2 cs2 := by
          intro imps b cs h'
          induction h' with
          | nil => exact ⟨CapSpec.empty, [], CapSpec.Equiv.refl _, .nil, .nil⟩
          | keptBase hj hlt' hor _ ihi =>
            obtain ⟨b2, cs2, hb2, hcs2, hs2⟩ := ihi
            exact ⟨_, cs2, CapSpec.Equiv.union hb2
              (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt'))), hcs2,
              .keptBase hj hlt' hor hs2⟩
          | candidate hj hlt' hni hna _ ihi =>
            obtain ⟨b2, cs2, hb2, hcs2, hs2⟩ := ihi
            exact ⟨b2, _, hb2, .cons
              (TransSpec.Equiv.toCap (TransSpec.Equiv.importContrib _ _ (htEq _ hlt'))) hcs2,
              .candidate hj hlt' hni hna hs2⟩
        exact aux hics1
      obtain ⟨b2, cs2, hb2, hcs2, hspec2⟩ := hics2
      obtain ⟨kept2, _, hgd2⟩ := GreedyDrops.congr hb2 (CapSpec.Equiv.refl _) .nil hcs2.sortCandSpecs hgd1
      let entry : Regula.Closed.UnusedImport :=
        { module := m, imported := u.module, isExported := u.isExported, isMeta := u.isMeta }
      exact ⟨entry, (hmem entry).mpr (.inr ⟨i, List.mem_range.mpr hi, modData, needs, b2, cs2, dropped, kept2, u,
        hmn, hmd, hmc, hmod, hns2, hspec2, hgd2, hu, rfl⟩), rfl, rfl⟩

end RegulaSpecification.UnusedImports
