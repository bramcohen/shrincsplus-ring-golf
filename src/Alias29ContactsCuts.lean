import Alias29ContactsEval
import Alias29ContactsCaps
import Alias29ContactsMasks

namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Contacts.Masks Finset
set_option maxRecDepth 5000
set_option maxHeartbeats 600000
open scoped Classical

structure Cut where
  stop : Bool
  ar : Bool
  bs : Bool
  ct : Bool
  bt : Bool
def Cut.index (u : Cut) :=
  if u.stop then 16 else u.ar.toNat + 2*u.bs.toNat + 4*u.ct.toNat + 8*u.bt.toNat

theorem cutEval (u : Cut) (a b c : Nat) :
    cell a b c u.index =
    if u.stop then 0 else smaller (if u.ar then a else 12)
      (if u.bs then b else if u.bt && c=0 then 13 else 14)
      (if u.ct then c else 23) := by
  rcases u with ⟨s,r,t,v,h⟩
  cases s <;> cases r <;> cases t <;> cases v <;> cases h <;> rfl

def cuts (x y : End) (m : Mask) : Cut :=
  ⟨((m 2 || m 3) && decide (x.mid=y.opp)) || (m 0 && decide (x.leaf=y.sib)) ||
    (m 2 && touches x y false) || (m 3 && touches x y true),
   (m 2 || m 3) && decide (x.opp=y.opp), m 0 && decide (x.sib=y.sib),
   m 1 && decide (x.leaf=y.leaf), m 1 && decide (x.sib=y.leaf)⟩

def excluded (u : Cut) (x y : GuardWord) :=
  u.stop ≠ true ∧ (u.ar=true → x.a < y.a) ∧ (u.bs=true → x.b < y.b) ∧
    (u.ct=true → x.c < y.c) ∧ (u.bt=true → y.c=0 → x.b≠13)

theorem forced (x y : End) (m : Mask) : avoids x y m ↔
    (m 0=true → ¬GuardS x y) ∧ (m 1=true → ¬GuardT x y) ∧
    ((m 2=true ∨ m 3=true) → ¬GuardR x y) ∧
    (m 2=true → ¬GuardX x y false) ∧ (m 3=true → ¬GuardX x y true) := by
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    simp [supplies] at a b c d
    tauto
  · rintro ⟨a,b,c,d,e⟩ i
    fin_cases i <;> simp [supplies] <;> tauto

theorem avoidCut (x y : End) (m : Mask) :
    avoids x y m ↔ excluded (cuts x y m) x.word y.word := by
  rw [forced]
  simp only [GuardS,GuardT,GuardR,GuardX,Pair,excluded,cuts,touches,
    Ne,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [not_or,not_and,not_le, and_imp,imp_and]
  constructor
  · rintro ⟨⟨s,S⟩,⟨T,t⟩,⟨r,R⟩,l,h⟩
    exact ⟨⟨⟨⟨r,s⟩,l⟩,h⟩,R,S,T,fun i j a b => t i j b a⟩
  · rintro ⟨⟨⟨⟨r,s⟩,l⟩,h⟩,R,S,T,t⟩
    exact ⟨⟨s,S⟩,⟨T,fun i j b a => t i j a b⟩,⟨r,R⟩,l,h⟩

theorem smallCount {a b c : Nat} (ha : a ≤ 12) (hb : b ≤ 14) (hc : c ≤ 23) :
    smaller a b c = ∑ r : Rank, if first r.1 < a ∧ second r.1 < b ∧ third r.1 < c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> simp [smaller]
  rw [physicalRect (by omega) (by omega) (by omega)]
  simp

theorem extCount (u : Cut) (y : GuardWord) :
    cell y.a y.b y.c u.index = ∑ r : Rank, if excluded u (word r.1) y then 1 else 0 := by
  rw [cutEval]
  split
  · rename_i h;simp [excluded,h]
  · rename_i h
    have ya := y.first
    have yb := y.second
    have yc := y.total
    rw [smallCount (by split <;> omega) (by split_ifs <;> omega) (by split <;> omega)]
    apply sum_congr rfl
    intro r _
    have e := PhysicalRanks.valid r.1
    have q : (first r.1 < (if u.ar then y.a else 12) ∧
      second r.1 < (if u.bs then y.b else if u.bt && y.c=0 then 13 else 14) ∧
      third r.1 < (if u.ct then y.c else 23)) ↔ excluded u (word r.1) y := by
      simp only [excluded,word,h,Bool.and_eq_true,decide_eq_true_eq]
      grind
    simp only [q]

#print axioms avoidCut
#print axioms extCount
end Short2755.Primary.RootGame.Alias29.FastPairs
