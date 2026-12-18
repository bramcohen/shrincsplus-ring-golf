import Alias29ContactsInitial
import Alias29PackedRank

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 400000
set_option maxRecDepth 7000

inductive Event where
  | silent | follow | depart | enter | visit | send
deriving DecidableEq, Repr

namespace Event
def central : Event → Bool
  | follow | depart => true
  | _ => false
def extra : Event → Bool
  | send => true
  | _ => false
def arrival : Event → Bool
  | visit | send | enter => true
  | _ => false
def live : Event → Bool
  | enter | follow => true
  | _ => false
def out : Event → Bool
  | depart | visit | send => true
  | _ => false
def bid (cap digit : ℕ) : Event → ℕ
  | follow | send => digit+1
  | visit | depart => cap+1
  | _ => 0
end Event

def emit (x : Site) (b : Bool) (y : Site) (c : Bool) : Event :=
  if x=y then if b=c then .follow else .depart
  else if step x b = step y c then .enter
  else if step x b = step y (!c) then .visit
  else if step x (!b) = step y (!c) then .send
  else .silent

theorem startEq (x y : Site) (b c : Bool) :
    (emit x b y c).central = true ↔ x=y := by
  unfold emit;split_ifs <;> simp_all [Event.central]

theorem endEq (x y : Site) (b c : Bool) :
    (emit x b y c).live = true ↔ step x b = step y c := by
  by_cases h : x=y
  · subst x
    by_cases e : b=c
    · simp [e,emit,Event.live]
    · simp [emit,e,Event.live,show step y b ≠ step y c from fun m => e (stepChoice m)]
  unfold emit
  split_ifs <;> simp_all [Event.live]

theorem differentPair (x y : Site) (b c : Bool) (ne : x≠y)
    (h : step x b = step y c) : step x (!b) ≠ step y (!c) := by
  intro e
  exact ne (pairParent (b:=c) (by rw [←h];exact pairStep _ _) (by rw [←e];exact pairStep _ _))

theorem bidEq (x y : Site) (b c : Bool) (cap digit : ℕ) :
    (emit x b y c).bid cap digit =
      if step x b = step y (!c) then cap+1
      else if step x (!b)=step y (!c) then digit+1 else 0 := by
  by_cases h : x=y
  · subst x
    cases b <;> cases c <;> simp [emit,Event.bid,distinct,Ne.symm (distinct y)]
  by_cases m : step x b = step y c
  · have s := differentPair x y b c h m
    simp [emit,h,m,s,stepDiff,Event.bid]
  unfold emit
  split_ifs <;> simp_all [Event.bid]

def source (y : Site) (c : Bool) : Site :=
  ⟨(y.val + 1024 + c.toNat) % 2049,Nat.mod_lt _ (by decide)⟩

theorem requiredSource {x y : Site} {b c : Bool} (ne : x≠y)
    (e : step x b = step y c) : x = source y c ∧ b=(!c) := by
  have d : b ≠ c := by
    rintro rfl
    have k := childInjective (eqChild _ _ _ _ e)
    have := x.isLt;have := y.isLt
    unfold Geometry.same at k
    exact ne (Fin.ext (by omega))
  have m : b=(!c) := by cases b <;> cases c <;> simp_all
  have g := eqChild _ _ _ _ e
  have f : (b.toNat:ℤ) = 1-(c.toNat:ℤ) := by rw [m];cases c <;> decide
  rw [f] at g
  have a := (otherParent (bitNat c)).mp g
  refine ⟨Fin.ext ?_,m⟩
  have := x.isLt
  unfold Geometry.same at a
  unfold source
  simp only
  omega

def requirement (y : Site) (c : Bool) (e : Event) : Site × Bool :=
  match e with
  | .enter => (source y c,!c)
  | .visit => (source y (!c),c)
  | .send => (source y (!c),!c)
  | _ => (y,c)

theorem forced {x y : Site} {b c : Bool} (h : (emit x b y c).arrival=true) :
    (x,b)=requirement y c (emit x b y c) := by
  unfold emit at h ⊢
  split_ifs at h ⊢ <;> simp only [Event.arrival,Bool.false_eq_true] at h
  · rename_i n e
    exact Prod.ext (requiredSource n e).1 (requiredSource n e).2
  · rename_i n _ e
    exact Prod.ext (requiredSource n e).1 (by simpa [requirement] using (requiredSource n e).2)
  · rename_i n _ _ e
    exact Prod.ext (requiredSource n e).1 (by simpa [requirement] using (requiredSource n e).2)

def event (a w : Path) (t : ℕ) := emit (a.site t) (a.dir t) (w.site t) (w.dir t)
theorem eventCarry (a w : Path) (t : ℕ) : (event a w t).live = (event a w (t+1)).central := by
  apply Bool.eq_iff_iff.mpr
  rw [event,event,endEq,startEq,a.follows,w.follows]

theorem offered {H A : Type} (d : H → A → Draw) (w : Path) (start : ℕ) (cap : Fin 4 → ℕ)
    (h : H) (z : A) (i : Fin 4) :
    offer d w start cap h z i =
      (event (d h z).path w (start+i.val)).bid (cap i) ((d h z).digit (start+i.val)) := by
  simp only [offer,event,bidEq,Sibling,(d h z).path.follows]
  rfl

def unitTape (a : Path) : Tapes Unit := ⟨fun _ => a.site, fun _ => a.dir,fun _ => a.follows⟩

theorem arrivalEq (a w : Path) (t : ℕ) :
    (event a w t).arrival = true ↔ Used (unitTape a) w t () := by
  simp only [event,emit,Used,unitTape,a.follows]
  cases w.dir t <;> split_ifs <;> simp_all [Event.arrival]

theorem extraEq (a w : Path) (t : ℕ) :
    (event a w t).extra = true ↔ Extra (unitTape a) w t () := by
  simp only [event,emit,Extra,incomingEq,Used,unitTape,a.follows]
  cases w.dir t <;> split_ifs <;> simp_all [Event.extra]

theorem leave (a w : Path) (t : ℕ) (e : (event a w t).out=true) :
    Release (unitTape a) w t () (event a w t).extra := by
  by_cases h : (event a w t).extra=true
  · rw [h]; exact sendRelease _ _ ((extraEq ..).mp h)
  rw [Bool.eq_false_iff.mpr h]
  apply normalRelease
  change a.site (t+1)=Sibling w t
  rw [a.follows,Sibling]
  unfold event emit at e h
  split_ifs at e h <;> simp_all only [Event.extra,Event.out,Bool.false_eq_true,not_true_eq_false]
  rename_i ne
  have m : a.dir t = !(w.dir t) := by
    cases f : a.dir t <;> cases g : w.dir t <;> simp_all
  rw [m]

#print axioms offered
#print axioms forced
#print axioms leave
end Short2755.Primary.RootGame.Alias29.Reentry
