import Uniform2752InteriorBandPartition
import Uniform2752InteriorBandSmallCells
import Uniform2752InteriorBandArcs
import Uniform2752InteriorBandLateForest

/-! The finite description type of the interior joint closure
(InteriorJointClosure2752 section 2.1) and its band key (section 2.2).
Every field ranges over a finite type, so `DecidableEq` and `Fintype`
are synthesized. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- An ordered tuple of at most `maxLen` distinct elements. -/
abbrev InjTuple (maxLen : ℕ) (α : Type) [DecidableEq α] [Fintype α] : Type :=
  Σ m : Fin (maxLen + 1), { f : Fin m.val → α // Function.Injective f }

def InjTuple.len {maxLen : ℕ} {α : Type} [DecidableEq α] [Fintype α]
    (t : InjTuple maxLen α) : ℕ := t.1.val

def InjTuple.toList {maxLen : ℕ} {α : Type} [DecidableEq α] [Fintype α]
    (t : InjTuple maxLen α) : List α := List.ofFn t.2.1

theorem InjTuple.nodup {maxLen : ℕ} {α : Type} [DecidableEq α] [Fintype α]
    (t : InjTuple maxLen α) : t.toList.Nodup :=
  List.nodup_ofFn.mpr t.2.2

/-- An ordinary grid marker: age `0..7` and position `0..128`
(`Sieve.Columns.Fanout.Key`). -/
abbrev GridKey := Fin 8 × Fin 129

/-- The late terms that occur in some forest of height `1..8` and side `0` or `1`. -/
def lateTerms : Finset EndTree.Term :=
  (Icc 1 8).biUnion fun h => (range 2).biUnion fun b => EndTree.forest h b

abbrev LateTerm := { m : EndTree.Term // m ∈ lateTerms }

/-- The ordinary choice at one slot. `earlyPoly m` is a subset of the
thinned occupied grid markers of at most four elements; `lateTree m` is
an occupied late term. -/
inductive OrdTerm : Type
  | unit
  | direct
  | outer
  | earlyPoly (m : { s : Finset GridKey // s.card ≤ 4 })
  | lateTree (m : LateTerm)
  deriving DecidableEq

/-- `OrdTerm` as a sum of finite types, for the `Fintype` instance. -/
def OrdTerm.code : OrdTerm → Fin 3 ⊕ { s : Finset GridKey // s.card ≤ 4 } ⊕ LateTerm
  | .unit => .inl 0
  | .direct => .inl 1
  | .outer => .inl 2
  | .earlyPoly m => .inr (.inl m)
  | .lateTree m => .inr (.inr m)

theorem OrdTerm.code_injective : Function.Injective OrdTerm.code := by
  intro x y h
  cases x <;> cases y <;> simp_all [OrdTerm.code] <;> omega

instance : Fintype OrdTerm :=
  Fintype.ofInjective OrdTerm.code OrdTerm.code_injective

/-- A finite request site: a large arc, a small-marker slot, or one of
four sites at a turn. -/
abbrev ReqSite := Sieve.Large.Arc ⊕ Fin 28 ⊕ (Fin 44 × Fin 4)

/-- The description of one path of a draw, sections 2.1 (1)-(5). -/
structure Desc (k : Fin 3) (q : ℕ) where
  date : Fin 28
  triple : Bool
  initCenters : Finset (Fin q)
  blockExits : Fin 11 → Fin 29
  blockCenters : Fin 12 → Fin 29
  unresMask : Fin 11 → Fin 16
  extraArr : Fin 44 → InjTuple 14 (Fin q)
  compulsoryArr : Option (Fin 44 × Fin q)
  largeArcs : Finset Sieve.Large.Arc
  smallSeq : InjTuple 28 Sieve.Small.Marker
  nearCase : Fin 11
  ordChoice : Fin 44 → OrdTerm
  siteWitness : ReqSite → Option (Fin q)
  guardPerm : InjTuple 4 (Fin q)
  deriving DecidableEq

/-- The fields as one product of finite types. -/
def Desc.equiv (k : Fin 3) (q : ℕ) : Desc k q ≃
    Fin 28 × Bool × Finset (Fin q) × (Fin 11 → Fin 29) × (Fin 12 → Fin 29) ×
      (Fin 11 → Fin 16) × (Fin 44 → InjTuple 14 (Fin q)) × Option (Fin 44 × Fin q) ×
      Finset Sieve.Large.Arc × InjTuple 28 Sieve.Small.Marker × Fin 11 ×
      (Fin 44 → OrdTerm) × (ReqSite → Option (Fin q)) × InjTuple 4 (Fin q) where
  toFun x := (x.date, x.triple, x.initCenters, x.blockExits, x.blockCenters, x.unresMask,
    x.extraArr, x.compulsoryArr, x.largeArcs, x.smallSeq, x.nearCase, x.ordChoice,
    x.siteWitness, x.guardPerm)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
    y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.2.1,
    y.2.2.2.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2.2.2.2.2.1,
    y.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv x := rfl
  right_inv y := rfl

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance (k : Fin 3) (q : ℕ) : Fintype (Desc k q) :=
  Fintype.ofEquiv _ (Desc.equiv k q).symm

/-- Exit counts of the first nine blocks. -/
def exits9 {k : Fin 3} {q : ℕ} (x : Desc k q) : Fin 9 → ℕ :=
  fun b => (x.blockExits (Fin.castLE (by omega) b)).val

/-- The band key of a description. -/
def descKey {k : Fin 3} {q : ℕ} (x : Desc k q) : Bands.PathKey where
  triple := x.triple
  date := x.date.val
  exits := Bands.adjusted k (exits9 x)

theorem descKey_valid_of {k : Fin 3} {q : ℕ} (x : Desc k q)
    (date : x.date.val ∈ Bands.dates k x.triple) (exits : ∀ b, exits9 x b ≤ q) :
    (descKey x).Valid k q :=
  ⟨date, Bands.adjusted_bound exits⟩

#print axioms descKey_valid_of
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
