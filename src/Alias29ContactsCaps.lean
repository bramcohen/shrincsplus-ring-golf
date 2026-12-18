import Alias29ContactsCDF

namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def both (a b : End) (v : Bool) := if v then b else a
def pick (x y : Bool) (a b : Nat) : Option Nat :=
  if x then some (if y then max a b else a)
  else if y then some b else none

def permitted (n : Nat) (o : Option Nat) : Prop := ∃ k,o = some k ∧ n ≤ k

theorem pickIff (x y : Bool) (a b n : Nat) : permitted n (pick x y a b) ↔
    (x=true ∧ n ≤ a) ∨ (y=true ∧ n ≤ b) := by
  cases x <;> cases y <;> simp [pick,permitted]

def touches (a t : End) (v : Bool) :=
  decide (step t.opp v = step a.mid false ∨ step t.opp v = step a.mid true)

def freeR (a b t : End) :=
  decide (a.mid=t.opp ∨ b.mid=t.opp) ||
    ((touches a t false || touches b t false) && (touches a t true || touches b t true))

def capR (a b t : End) :=
  if freeR a b t then some 11
  else pick (decide (a.opp=t.opp)) (decide (b.opp=t.opp)) a.word.a b.word.a

def capS (a b t : End) :=
  if a.leaf=t.sib ∨ b.leaf=t.sib then some 13
  else pick (decide (a.sib=t.sib)) (decide (b.sib=t.sib)) a.word.b b.word.b

def capT (a b t : End) :=
  match pick (decide (a.leaf=t.leaf)) (decide (b.leaf=t.leaf)) a.word.c b.word.c with
  | some u => some u
  | none =>
      if (a.sib=t.leaf ∧ a.word.b=13) ∨ (b.sib=t.leaf ∧ b.word.b=13) then some 0 else none

theorem testR (a b t : End) : permitted t.word.a (capR a b t) ↔
    (GuardR a t ∨ GuardR b t) ∨ ∀ v,GuardX a t v ∨ GuardX b t v := by
  have free : (freeR a b t=true) ↔ (a.mid=t.opp ∨ b.mid=t.opp) ∨
      ∀ v,GuardX a t v ∨ GuardX b t v := by simp [freeR,touches,GuardX,Pair,Bool.forall_bool]
  unfold capR GuardR
  split
  · rename_i h;rw [free] at h
    have e := t.word.first
    simp only [permitted,Option.some.injEq,exists_eq_left',e]
    tauto
  · rename_i h;rw [free] at h
    simp only [pickIff,decide_eq_true_eq];tauto

theorem testS (a b t : End) : permitted t.word.b (capS a b t) ↔ GuardS a t ∨ GuardS b t := by
  unfold capS GuardS
  split
  · have e := t.word.second
    simp only [permitted,Option.some.injEq,exists_eq_left',e]
    tauto
  · simp only [pickIff,decide_eq_true_eq];tauto

theorem testT (a b t : End) : permitted t.word.c (capT a b t) ↔ GuardT a t ∨ GuardT b t := by
  have e := pickIff (decide (a.leaf=t.leaf)) (decide (b.leaf=t.leaf)) a.word.c b.word.c t.word.c
  simp only [decide_eq_true_eq] at e
  unfold capT GuardT
  split
  · rename_i k h
    rw [h] at e
    simp [permitted] at e ⊢
    have z : t.word.c=0 → t.word.c ≤ k := by omega
    tauto
  · rename_i h
    rw [h] at e
    have z : ¬((a.leaf=t.leaf ∧ t.word.c ≤ a.word.c) ∨ (b.leaf=t.leaf ∧ t.word.c ≤ b.word.c)) := by rw [←e];simp [permitted]
    split
    · simp [permitted];tauto
    · have q : ¬permitted t.word.c none := by simp [permitted]
      tauto

theorem testCaps (a b t : End) : Guard (both a b) t ↔
    permitted t.word.a (capR a b t) ∧ permitted t.word.b (capS a b t) ∧
      permitted t.word.c (capT a b t) := by
  simp only [testR,testS,testT,Guard,Bool.exists_bool,both,Bool.false_eq_true,↓reduceIte]
  tauto

#print axioms testCaps
end Short2755.Primary.RootGame.Alias29.FastPairs
