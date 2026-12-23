import Uniform2754ChainThreeShell
import Uniform2754ChainThreeLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


private def finishPath (w : Contacts.Path) (d : ℕ) (b : Bool) : Contacts.Path :=
  Late.Ordered.travel (w.site 0) (fun i => if i = d then b else w.dir i)

private theorem finishSite (w : Contacts.Path) (d : ℕ) (b : Bool) (i : ℕ) (hi : i ≤ d) :
    (finishPath w d b).site i = w.site i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Path.follows,ih (by omega),w.follows]
    change _root_.Short2755.Primary.RootGame.Alias29.step _ (if i=d then b else _) = _
    rw [if_neg (by omega : i ≠ d)]

theorem shortChild (a w : Contacts.Path) (t d : ℕ) (hd : d ≤ 10)
    (same : a.site 0 = w.site t) (b c : Bool) :
    _root_.Short2755.Primary.RootGame.Alias29.step (a.site d) b = _root_.Short2755.Primary.RootGame.Alias29.step (w.site (t+d)) c ↔
      (∀ i < d, a.dir i = w.dir (t+i)) ∧ b = c := by
  have finish (p : Contacts.Path) (u : ℕ) (z : Bool) :
      (finishPath p (u+d) z).site (u+(d+1)) =
        _root_.Short2755.Primary.RootGame.Alias29.step (p.site (u+d)) z := by
    rw [←Nat.add_assoc,Path.follows,finishSite _ _ _ _ le_rfl]
    change _root_.Short2755.Primary.RootGame.Alias29.step _ (if u+d=u+d then z else _) = _
    rw [if_pos rfl]
  let P := finishPath a (0+d) b
  let Q := finishPath w (t+d) c
  have same0 : P.site 0 = Q.site t :=
    same.trans (finishSite w _ c t (Nat.le_add_right ..)).symm
  constructor
  · intro e
    have h : P.site (0+(d+1)) = Q.site (t+(d+1)) := by
      unfold P Q
      rw [finish,finish,zero_add]
      exact e
    have eq : read P 0 (d+1) = read Q t (d+1) := by
      apply faithful
      have m := congrArg Fin.val h
      rw [position,position,same0] at m
      have u := Reentry.small (d+1) (read P 0 (d+1))
      have v := Reentry.small (d+1) (read Q t (d+1))
      have z := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤11 by omega)
      norm_num at z
      omega
    constructor
    · intro i hi
      have m := congrFun eq ⟨i,by omega⟩
      simpa only [read,P,Q,finishPath,Late.Ordered.travel,zero_add,if_neg hi.ne,
        if_neg (show t+i ≠ t+d by omega)] using m
    have m := congrFun eq ⟨d,by omega⟩
    simpa only [read,P,Q,finishPath,Late.Ordered.travel,if_true] using m
  rintro ⟨h,rfl⟩
  have eq : read a 0 d = read w t d := by
    funext i
    simpa only [read,zero_add] using h i i.isLt
  have z : a.site d = w.site (t+d) := by
    rw [←Fin.val_inj,show a.site d = a.site (0+d) by rw [zero_add],position,position,same,eq]
  rw [z]

def ride (j : Fin 44) (s : Fin 3) (r : Ticket) (z : Tape k) : Contacts.Path :=
  ⟨center j s r z,centerBit j s r z,fun _ => rfl⟩

def departure (j : Fin 44) (z : Tape k) (d : ℕ) :=
  if h : j.val+1+d < 44 then z.1.2 ⟨_,h⟩ else false

def running (j : Fin 44) (z : Tape k) (d : ℕ) :=
  ∀ i < d, departure j z i = false

def ticketTest (j : Fin 44) (r : Ticket) (z : Tape k) (d : ℕ) :=
  running j z d ∧ (departure j z d = true ∨
    Event.digits r (j.val+1+d) ≤ Paths.ordinary z.2.1 (j.val+1+d))

theorem rideTest (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) (d : ℕ) (hd : d ≤ 2) :
    service (center j s r z d) (centerBit j s r z d)
      (Paths.ordinary z.2.1 (j.val+1+d)) (Event.path k r)
      (Event.digits r (j.val+1+d)) (j.val+1+d) ↔
    ticketTest j r (relativeTape j hj s r z) d := by
  let a := ride j s r z
  let w := Event.path k r
  have h := shortChild a w (j.val+1) d (by omega) rfl
  have same : running j (relativeTape j hj s r z) d ↔ ∀ i < d, a.dir i = w.dir (j.val+1+i) := by
    unfold running
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [departure,dif_pos (by omega),relativeBit]
    change Bool.xor (a.dir i) (w.dir (j.val+1+i)) = false ↔ _
    cases a.dir i <;> cases w.dir (j.val+1+i) <;> decide
  unfold service Sibling ticketTest
  rw [same,departure,dif_pos (by omega),relativeBit,relativeWord]
  change (_root_.Short2755.Primary.RootGame.Alias29.step (a.site d) (a.dir d) = _root_.Short2755.Primary.RootGame.Alias29.step (w.site (j.val+1+d)) (!(w.dir (j.val+1+d))) ∨
    _root_.Short2755.Primary.RootGame.Alias29.step (a.site d) (!(a.dir d)) = _root_.Short2755.Primary.RootGame.Alias29.step (w.site (j.val+1+d)) (!(w.dir (j.val+1+d))) ∧ _) ↔
    _ ∧ (Bool.xor (a.dir d) (w.dir (j.val+1+d)) = true ∨ _)
  rw [h,h]
  cases a.dir d <;> cases w.dir (j.val+1+d) <;> simp

#print axioms rideTest

def trial (j : Fin 44) (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) (z : Tape k) (e : ℕ) :=
  ticketTest j r z (e-1) ∨
  ∃ l, l ∉ Set.range g ∧ service ((Event.path k (a l)).site (j.val+e))
    (Event.turn (a l) (j.val+e)) (Event.digits (a l) (j.val+e))
    (Event.path k r) (Event.digits r (j.val+e)) (j.val+e)

theorem relativePass (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) (e : ℕ) :
    passesUntil (remaining j) (test j (s,g) a r z) e ↔
    passesUntil (remaining j) (trial j g a r (relativeTape j hj s r z)) e := by
  have h (i : ℕ) (p : 0 < i) (u : i ≤ remaining j) :
      test j (s,g) a r z i ↔ trial j g a r (relativeTape j hj s r z) i := by
    have h := rideTest (s:=s) hj r z (i-1) (by unfold remaining at u; omega)
    rw [show j.val+1+(i-1) = j.val+i by omega] at h
    exact or_congr h Iff.rfl
  constructor
  · rintro ⟨u,m,d⟩
    exact ⟨u,fun p y => m p ((h e p u).mpr y),fun i p t y => (h i p t).mp (d i p t y)⟩
  rintro ⟨u,m,d⟩
  exact ⟨u,fun p y => m p ((h e p u).mp y),fun i p t y => (h i p t).mpr (d i p t y)⟩

theorem outsideUpdate (g : Fin 3 ↪ Fin n) (a : Bucket n) (r x : Ticket) (e i b : ℕ) (l : Fin n) :
    outside j e g k (Function.update a (g 2) x) r l i b ↔ outside j e g k a r l i b := by
  by_cases h : l = g 2
  · subst l
    simp [outside,show g 2 ∈ Set.range g from ⟨2,rfl⟩]
  simp only [outside,Function.update_of_ne h]

def meter (j : Fin 44) (g : Fin 3 ↪ Fin n) (k : Fin 3) (a : Bucket n) (r : Ticket) (e : ℕ) :=
  if cubic j then (1:ℚ) else charge n (Ordinary2754.cap n) j e g k a r

theorem meterUpdate (g : Fin 3 ↪ Fin n) (a : Bucket n) (r x : Ticket) (e : ℕ) :
    meter j g k (Function.update a (g 2) x) r e = meter j g k a r e := by
  simp only [meter,charge,witness,outsideUpdate]

theorem meterNN (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) (e : ℕ) :
    0 ≤ meter j g k a r e := by
  unfold meter
  split
  · norm_num
  exact chargeNN ..

def weighted (j : Fin 44) (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket)
    (z : Tape k) : ℚ :=
  ∑ e : Fin 4, if passesUntil (remaining j) (trial j g a r z) e.val then meter j g k a r e.val else 0

theorem oneCase (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) (z : Tape k)
    (e : Fin 4) (h : passesUntil (remaining j) (trial j g a r z) e.val) :
    weighted j g a r z = meter j g k a r e.val := by
  obtain ⟨u,_,unique⟩ := uniqueMiss j (trial j g a r z)
  unfold weighted
  rw [sum_eq_single e,if_pos h]
  · intro v _ ne
    exact if_neg fun p => ne ((unique v p).trans (unique e h).symm)
  simp

#print axioms relativePass
#print axioms oneCase

theorem takeCase (i : Fin 25) (hj : j.val ≤ 27) (a : Bucket (i.val+4))
    (r : Ticket) (p : Tape k × Tape k) (e : Fin 4)
    (ok : passesUntil (remaining j) (test j (s,roles i) a r p.1) e.val) :
    routeFee i j k hj s a r p =
      Masks.ind (pins j.val k (recover j hj (roles i) s a r p) r (s,roles i)) *
        meter j (roles i) k a r e.val := by
  by_cases c : cubic j
  · simp only [routeFee,plain,meter,if_pos c,mul_one]
  obtain ⟨v,_,unique⟩ := uniqueMiss j (test j (s,roles i) a r p.1)
  simp only [routeFee,if_neg c,selected]
  rw [sum_eq_single e,if_pos ok]
  · have h := meterUpdate (j:=j) (k:=k) (roles i) a r
      (((route (cut j s hj) k ((firstFrame k r j.val).turnBit true)).symm p).1) e.val
    rw [←h]
    simp only [terms,recover,meter,if_neg c]
  · intro u _ ne
    exact if_neg fun p => ne ((unique u p).trans (unique e ok).symm)
  simp

#print axioms takeCase

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
