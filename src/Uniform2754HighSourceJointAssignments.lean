import Uniform2754HighSourceJointFuture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
section
inductive Seat where
  | A | B | C
def atSeat {α : Type} (m : α × α × α) : Seat → α
  | .A => m.1 | .B => m.2.1 | .C => m.2.2

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
def prep := atSeat (P.A,P.B,P.C)
def atStop (a : Seat) : Stop → Ticket → Prop
  | none => prep P a
  | some (d,r) => pin k t d r (prep P a)

def aux : Stop → ℚ
  | none => 1/2048
  | some _ => 1

theorem stopFee (a : Seat) (x : Stop) :
    aux x * probability (atStop P a x) = atSeat (costs P x) a := by
  cases x with
  | none =>
    cases a <;> simp only [aux,atStop,prep,atSeat,costs,bill,Prefix.fees,Nat.cast_one] <;> ring
  | some p =>
    obtain ⟨d,r⟩ := p
    cases a <;> simp only [aux,atStop,prep,atSeat,costs,one_mul]

structure Plan (t : ℕ) where
  stop : Stop
  rel : Release
  time : ∀ d r, stop=some (d,r) → rel.time.val=t+d
  enough : t+2≤rel.time.val

def shown (k : Fin 3) (u : Plan t) (a : Ticket) : Option Trace :=
  u.stop.map fun _ => observe u.rel k a

def fresh (u : Plan t) (a : Ticket) : Option Trace :=
  u.stop.map fun p => readFrom u.rel p.2 a

theorem stopTrace (u : Plan t) (a : Seat) (x y : Ticket) (h : atStop P a u.stop x)
    (e : holds u.rel.prev u.rel.cut y x) : shown k u x=fresh u y := by
  unfold shown fresh
  cases q : u.stop with
  | none => rfl
  | some z =>
    obtain ⟨d,r⟩ := z
    rw [q] at h
    have g : (Event.path k x).site u.rel.time.val=r := by rw [u.time d r q]; exact h.2
    exact congrArg some (sameTrace u.rel k g e)

def keeps := ∀ (u : Plan t) (a : Seat) (x y : Ticket),
    known u.rel.time u.rel.cut x y → (prep P a x ↔ prep P a y)

theorem stopPast (p : keeps P) (u : Plan t) (a : Seat) (x y : Ticket)
    (e : known u.rel.time u.rel.cut x y) : atStop P a u.stop x ↔ atStop P a u.stop y := by
  cases q : u.stop with
  | none => exact p u a x y e
  | some z =>
    obtain ⟨d,r⟩ := z
    simp only [atStop,pin,p u a x y e,←u.time d r q,knownSite k e _ le_rfl]

theorem startPast : keeps (starts s f k t) := by
  intro u a x y e
  have b := u.enough
  have h : s.a ≤ 1 := by cases s <;> decide
  have l : s.b ≤ 1 := by cases s <;> decide
  cases a <;> simp only [prep,atSeat,starts,marker]
  · rw [knownSite k e (t+s.a) (by omega)]
  · rw [knownSite k e (t+1) (by omega)]
  · rw [knownSite k e (t+(s.b+1)) (by omega)]
#print axioms stopTrace
#print axioms startPast
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

def continuationFee :=
  probability (fun x : Bucket 3 => T (fun i => fresh (U i) (x i)))

def scaled (a b c : Seat) :=
  let g : Fin 3 → Seat := ![a,b,c]
  (∏ i, aux (U i).stop) * probability (fun x : Bucket 3 =>
    history (fun i => atStop P (g i) (U i).stop) x ∧ T (fun i => shown k (U i) (x i)))

theorem scaledEq (p : keeps P) (a b c : Seat) :
    scaled P U T a b c =
      atSeat (costs P (U 0).stop) a * atSeat (costs P (U 1).stop) b *
      atSeat (costs P (U 2).stop) c * continuationFee U T := by
  let g : Fin 3 → Seat := ![a,b,c]
  let H := fun i => atStop P (g i) (U i).stop
  have q := separate (fun i => (U i).rel) H
    (fun x => T (fun i => shown k (U i) (x i)))
    (fun y => T (fun i => fresh (U i) (y i)))
    (fun i x y e => stopPast P p (U i) (g i) x y e)
    (fun x y h e => iff_of_eq (congrArg T (funext fun i =>
      stopTrace P (U i) (g i) (x i) (y i) (h i) (e i))))
  change (∏ i, aux (U i).stop) * probability (fun x => history H x ∧
    T (fun i => shown k (U i) (x i))) = _
  rw [q,←mul_assoc,←Finset.prod_mul_distrib,Fin.prod_univ_three]
  simp only [H,stopFee]
  rfl

open Seat
def sumSeats :=
  scaled P U T .A .B .C + scaled P U T .A .C .B + scaled P U T .B .A .C +
  scaled P U T .B .C .A + scaled P U T .C .A .B + scaled P U T .C .B .A

theorem assigned (p : keeps P) :
    sumSeats P U T = total (costs P (U 0).stop) (costs P (U 1).stop) (costs P (U 2).stop) *
      continuationFee U T := by
  simp only [sumSeats,scaledEq P U T p,atSeat,total]
  ring
#print axioms assigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
