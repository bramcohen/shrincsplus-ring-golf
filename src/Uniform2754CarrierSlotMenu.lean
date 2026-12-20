import Uniform2754CarrierSlotParts

/-! A slot menu records exactly what survives after dropping label names.
A sorted group of size m has m+1 possible return counts. A ticket
contributes a single mark with either return flag. -/
namespace Uniform2754.CarrierSlot
noncomputable section

structure Rule where
  cut : ℕ
  capacity : ℕ → ℕ
  rate : ℕ → Rate
  stop : ℕ → ℕ → ℕ → Option ℕ
  q : ℕ

def Rule.ready (u : Rule) (j g : ℕ) : Bool :=
  decide (g=0 ∨ j < u.cut ∧ g ≤ u.q * u.capacity j)

def choices (rate : Rate) (m : ℕ) :=
  (List.range (m+1)).map fun y => Part.mk rate y (m-y)

theorem choices_mem (p : Part) {rate : Rate} {m : ℕ}
    (e : p.rate = rate) (size : p.marks = m) : p ∈ choices rate m := by
  subst rate m
  refine List.mem_map.mpr ⟨p.yes,List.mem_range.mpr ?_,?_⟩
  · unfold Part.marks; omega
  · simp [Part.marks]

structure Tail where
  grades : List ℕ
  parts : List Part
  ticket : ℚ
deriving DecidableEq

def addTicket (u : Rule) (g k : ℕ) (p : Part) (y : Tail) : Tail :=
  ⟨k :: y.grades,p :: y.parts,min 1 ((u.capacity k : ℚ) / g) * y.ticket⟩

def packets (u : Rule) (b : ℕ) : ℕ → ℕ → List Tail
  | 0,_ => [⟨[],[],1⟩]
  | l+1,g => if g=0 then [⟨[],[],1⟩] else
      (List.range u.cut).flatMap fun k => if k < b then [] else
        (choices (u.rate k) 1).flatMap fun p =>
          (packets u b l (g-u.capacity k)).map (addTicket u g k p)

def finish (j g l : ℕ) (y : Tail) : Entry :=
  ⟨some (0,j,g,l,y.grades),y.parts,y.ticket⟩

def bump : Layout → Layout
  | none => none
  | some (n,b,h,l,xs) => some (n+1,b,h,l,xs)

def addGroup (p : Part) (y : Entry) : Entry :=
  ⟨bump y.layout,p :: y.parts,y.ticket⟩

def nextGrade (j r m : ℕ) := if m=r then j else j+1

def sorted (u : Rule) : ℕ → ℕ → ℕ → ℕ → List Entry
  | 0,_,_,_ => []
  | fuel+1,j,r,g => if u.ready j g then
      match u.stop j r g with
      | some l => (packets u j l g).map (finish j g l)
      | none => (List.range (r+1)).flatMap fun m =>
          if m=0 ∨ (m-1)*u.capacity j < g then
            (choices (u.rate j) m).flatMap fun p =>
              (sorted u fuel (nextGrade j r m) (r-m) (g-m*u.capacity j)).map (addGroup p)
          else []
    else []

def direct (u : Rule) (r g : ℕ) : List Entry :=
  if 0 < g ∧ ¬(u.ready 1 g = true ∧ u.stop 1 r g = some 0) then
    (choices (u.rate 0) 1).map fun p => ⟨none,[p],1⟩
  else []

def menu (u : Rule) (r g : ℕ) :=
  direct u r g ++ sorted u (u.cut+r+1) 1 r g

#print axioms choices_mem
end
end Uniform2754.CarrierSlot
