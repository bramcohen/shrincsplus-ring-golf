import Uniform2754LightCachedTable
import Uniform2754LightOptRow

/-! UNTESTED. Stage one can use a separately certified slot vector.
The hit proof need never expand the stage two fit under a root pass. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits Uniform2754.LightLiveFit

variable (q : Nat) (i : Fin 3) (d : Nat → JointStrip)

def rootFromSlots (slots : Nat → Nat) :=
  let u := fixedWidth i
  let base := (d 0).base
  let prev := fun g j => if j < 4 then base 5 g j else slots (16*g+(j-4)/4)
  bandPeak (denFixed u 1) (16*radixFixed 1) q (1000*advanceFixed u 1 q 1)
    (base 6) prev (fun k => (d k).counts 1) (fun k => (d k).lanes 1)
    4 (fun n => 16*(n%4))

theorem rootFromSlots_eq (c : TagCache) (slots : Nat → Nat)
    (ok : slots = (cachedTable q i d c).slots) :
    rootFromSlots q i d slots = (cachedTable q i d c).hits := by
  subst slots
  rfl

structure EndRows where
  slots : Nat × Nat
  extra : Nat × Nat
  hits : Nat × Nat

def EndRows.read (r : Nat × Nat) (L : Nat) (f : Nat → Nat) :=
  optRow r.1 r.2 L f

def EndRows.correct (r : Nat × Nat) (L : Nat) (f : Nat → Nat) :=
  0 < r.1 → ∀ n < L, unpackFast r.1 r.2 n = f n

variable (c : TagCache) (r : EndRows)

def endTable : LiveTable :=
  let a := cachedTable q i d c
  let slots := EndRows.read r.slots 96 a.slots
  { a with
    slots := slots
    extra := EndRows.read r.extra 48 a.extra
    hits := EndRows.read r.hits 24 (rootFromSlots q i d slots) }

structure EndChecks : Prop where
  slots : EndRows.correct r.slots 96 (cachedTable q i d c).slots
  extra : EndRows.correct r.extra 48 (cachedTable q i d c).extra
  hits : EndRows.correct r.hits 24 (rootFromSlots q i d (endTable q i d c r).slots)

theorem endTable_eq (ok : EndChecks q i d c r) :
    endTable q i d c r = cachedTable q i d c := by
  have hs : (endTable q i d c r).slots = (cachedTable q i d c).slots :=
    optRow_eq _ _ _ _ ok.slots
  have he : (endTable q i d c r).extra = (cachedTable q i d c).extra :=
    optRow_eq _ _ _ _ ok.extra
  have hh : (endTable q i d c r).hits = (cachedTable q i d c).hits :=
    Eq.trans (optRow_eq _ _ _ _ ok.hits) (rootFromSlots_eq q i d c _ hs)
  have rebuild (a : LiveTable) :
      a = ⟨a.tags, a.slots, a.extra, a.hits⟩ := rfl
  rw [rebuild (endTable q i d c r), hs, he, hh] <;> rfl

#print axioms endTable_eq
end Uniform2754.LightNumericBill
