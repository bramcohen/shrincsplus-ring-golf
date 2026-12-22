import Uniform2754ChainThreeInvoice
import Uniform2754OrdinaryHistoryNamed
import Alias29ContactsDrawAll
import Alias29Geometry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Paths PhysicalRanks

namespace Grant
abbrev Tape (k : Fin 3) := Core k × Vector11 × PhysicalRanks.Column × Event.Other k
variable {k : Fin 3} (t : Fin 44)

/-- A splice keeps the root and the rank of the whole current word.
The terminal direction pair travels with the terminal rank. -/
def splice (x y : Tape k) : Tape k :=
  ((x.1.1, fun i => if t < i then y.1.2 i else x.1.2 i),
    (fun b => if t.val < 4*b.val then y.2.1 b else x.2.1 b), y.2.2.1, x.2.2.2)

theorem twice (x y : Tape k) : splice t (splice t x y) (splice t y x) = x := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext i; by_cases h : t < i <;> simp [splice,h]
  · funext i; by_cases h : t.val < 4*i.val <;> simp [splice,h]

/-- The visit direction is fixed by the orientation of the frame. Only
the outward branch moves the physical continuation to the dormant slot. -/
def branch (visit : Bool) (p : Tape k × Tape k) :=
  if p.1.1.2 t = visit then p else (splice t p.1 p.2, splice t p.2 p.1)

theorem branchInv (visit : Bool) : Function.Involutive (branch (k:=k) t visit) := by
  rintro ⟨x,y⟩
  by_cases e : x.1.2 t = visit
  · simp [branch,e]
  have a : (splice t x y).1.2 t ≠ visit := by simpa [splice] using e
  simp only [branch, if_neg e, if_neg a, twice]

def flip (x : Tape k) : Tape k :=
  ((x.1.1, fun i => if i=t then !(x.1.2 i) else x.1.2 i), x.2)

theorem flipInv : Function.Involutive (flip (k:=k) t) := by
  intro x
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  by_cases h : i=t <;> simp [flip,h]

def route (k : Fin 3) (visit : Bool) : Ticket × Ticket ≃ Tape k × Tape k :=
  (Equiv.prodCongr (draw k) (draw k)).trans
    ((branchInv (k:=k) t visit).toPerm.trans (Equiv.prodCongr (flipInv (k:=k) t).toPerm (Equiv.refl _)))

theorem turn (visit : Bool) (x y : Ticket) :
    (route t k visit (x,y)).1.1.2 t = !(Event.turn x t.val) := by
  change (flip t (branch t visit (draw k x, draw k y)).1).1.2 t = _
  simp only [flip, if_true, branch]
  split <;> simp [splice,draw,sample]

theorem rank (visit : Bool) (x y : Ticket) (b : Fin 11) (h : 4*b.val ≤ t.val) :
    (route t k visit (x,y)).1.2.1 b = (draw k x).2.1 b := by
  change (branch t visit (draw k x,draw k y)).1.2.1 b = _
  unfold branch
  split <;> simp [splice,not_lt.mpr h]

theorem suffix (visit : Bool) (x y : Ticket) (i : Fin 44) (h : t < i) :
    let p := route t k visit (x,y)
    (if Event.turn x t.val = visit then p.1 else p.2).1.2 i = Event.turn x i.val := by
  have e : (draw k x).1.2 t = Event.turn x t.val := rfl
  change (if Event.turn x t.val = visit then
    flip t (branch t visit (draw k x,draw k y)).1 else
    (branch t visit (draw k x,draw k y)).2).1.2 i = _
  by_cases a : Event.turn x t.val = visit <;>
    simp only [branch, e, a, if_true, if_false, flip, splice, if_neg (ne_of_gt h), if_pos h] <;> rfl

theorem laterRank (visit : Bool) (x y : Ticket) (b : Fin 11) (h : t.val < 4*b.val) :
    let p := route t k visit (x,y)
    (if Event.turn x t.val = visit then p.1 else p.2).2.1 b = (draw k x).2.1 b := by
  have e : (draw k x).1.2 t = Event.turn x t.val := rfl
  change (if Event.turn x t.val = visit then
    flip t (branch t visit (draw k x,draw k y)).1 else
    (branch t visit (draw k x,draw k y)).2).2.1 b = _
  by_cases a : Event.turn x t.val = visit <;>
    simp only [branch, e, a, if_true, if_false, flip, splice, if_pos h]

theorem guard (visit : Bool) (x y : Ticket) :
    let p := route t k visit (x,y)
    (if Event.turn x t.val = visit then p.1 else p.2).2.2.1 = (draw k x).2.2.1 := by
  have e : (draw k x).1.2 t = Event.turn x t.val := rfl
  change (if Event.turn x t.val = visit then
    flip t (branch t visit (draw k x,draw k y)).1 else
    (branch t visit (draw k x,draw k y)).2).2.2.1 = _
  by_cases a : Event.turn x t.val = visit <;>
    simp only [branch, e, a, if_true, if_false, flip, splice]

variable {n : ℕ}

/-- Exchange just the endpoint ticket for a fresh draw. -/
def swap (l : Fin n) (p : Bucket n × Ticket) : Bucket n × Ticket :=
  (Function.update p.1 l p.2, p.1 l)

theorem swapInv (l : Fin n) : Function.Involutive (swap l) := by
  rintro ⟨a,x⟩
  simp [swap]

theorem replaced (l : Fin n) (f : Bucket n → ℚ) :
    avg f = avg (fun a : Bucket n => avg fun x => f (Function.update a l x)) := by
  have eq := avgCongr (swapInv l).toPerm (fun z => f z.1)
  rw [avgProd,avgProd] at eq
  simp only [avgConst] at eq
  exact eq

theorem transport (k : Fin 3) (visit : Bool) (f : Ticket → ℚ) :
    avg f = avg (fun p => f ((route t k visit).symm p).1) := by
  have eq := avgCongr (route t k visit) (fun z => f z.1)
  rw [avgProd] at eq
  simp only [avgConst] at eq
  exact eq

def bill (k : Fin 3) (F : Bucket n → Ticket → Tape k × Tape k → ℚ) :=
  avg (fun a => Load.unitCap k * avg (fun r => avg (F a r)))

private theorem exchange (c : ℚ) (f : Ticket → Ticket → ℚ) :
    avg (fun x => c * avg (f x)) = c * avg (fun r => avg (fun x => f x r)) := by
  unfold avg
  simp only [← mul_div_assoc, ← sum_div, ← mul_sum]
  rw [sum_comm]

theorem pinGrant (j : ℕ) (v : Names n) (visit : Ticket → Bool)
    (F : Bucket n → Ticket → Tape k × Tape k → ℚ)
    (cover : ∀ a r x y, Masks.ind (pins j k (Function.update a (v.2 2) x) r v) ≤
      F a r (route t k (visit r) (x,y))) :
    pinCost j k v ≤ bill k F := by
  unfold pinCost bill
  rw [replaced (v.2 2)]
  apply avgMono
  intro a
  rw [exchange (Load.unitCap k) (fun x r =>
    Masks.ind (pins j k (Function.update a (v.2 2) x) r v))]
  refine mul_le_mul_of_nonneg_left (avgMono fun r => ?_) (Load.capPos k)
  rw [transport t k (visit r)]
  apply avgMono
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := (route t k (visit r)).surjective p
  rw [Equiv.symm_apply_apply]
  exact cover a r x y

/-- At the right endpoint, complementing the outgoing bit matches exactly
the shared child. The other case is a send with the same rank word. -/
theorem childMatch (f : FrameOf) (d : ℕ) (a c : Site)
    (ha : f.atSite d a (1024 + size d)) (hc : f.atSite d c (size d))
    (b : Bool) : _root_.Short2755.Primary.RootGame.Alias29.step a b = _root_.Short2755.Primary.RootGame.Alias29.step c (!b) ↔ b = f.turnBit true := by
  cases e : f.reverse <;> cases b <;>
    simp [FrameOf.atSite,orient,Geometry.same,e,FrameOf.turnBit,Fin.ext_iff,_root_.Short2755.Primary.RootGame.Alias29.step] at ha hc ⊢ <;>
    omega

theorem routedChild (f : FrameOf) (d : ℕ) (a c : Site)
    (ha : f.atSite d a (1024 + size d)) (hc : f.atSite d c (size d))
    (x y : Ticket) :
    let b := (route t k (f.turnBit true) (x,y)).1.1.2 t
    (_root_.Short2755.Primary.RootGame.Alias29.step a (Event.turn x t.val) = _root_.Short2755.Primary.RootGame.Alias29.step c b ↔ Event.turn x t.val = f.turnBit true) ∧
    (_root_.Short2755.Primary.RootGame.Alias29.step a (!Event.turn x t.val) = _root_.Short2755.Primary.RootGame.Alias29.step c (!b) ↔ Event.turn x t.val ≠ f.turnBit true) := by
  dsimp only
  rw [turn, childMatch f d a c ha hc, childMatch f d a c ha hc]
  cases Event.turn x t.val <;> cases f.turnBit true <;> decide

def cut (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) : Fin 44 :=
  ⟨j.val+1+Ordinary2754.Triple.near s,by unfold Ordinary2754.Triple.near; split <;> omega⟩

abbrev GrantFee (n : ℕ) (k : Fin 3) := Fin 3 → Bucket n → Ticket → Tape k × Tape k → ℚ

def Covers (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (F : GrantFee n k) :=
  ∀ s a r x y, Masks.ind (pins j.val k (Function.update a (g 2) x) r (s,g)) ≤
    F s a r (route (cut j s hj) k ((firstFrame k r j.val).turnBit true) (x,y))

theorem shapeGrant (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (F : GrantFee n k) (ok : Covers j hj g F) :
    occurrenceCost (shape j.val 3) k n ≤ (n.descFactorial 3 : ℚ) * ∑ s, bill k (F s) := by
  refine (fixedThree j.val k g).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun s _ => ?_) (Nat.cast_nonneg _))
  exact pinGrant (cut j s hj) j.val (s,g) (fun r => (firstFrame k r j.val).turnBit true)
    (F s) (ok s)

#print axioms shapeGrant
#print axioms routedChild

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
