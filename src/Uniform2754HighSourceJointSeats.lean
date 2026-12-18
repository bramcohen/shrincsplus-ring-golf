import Uniform2754HighSourceJointFuture
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
