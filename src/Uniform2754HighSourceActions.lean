import Uniform2754HighSourceRule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) (n : ℕ) (x : Ticket)

def request (p : Ticket → Prop) : Rule (fun b : Bucket n => ∃ a, p (b a)) :=
  Rule.some (fun a b => p (b a)) (fun a => atLabel a p)

def Rule.bits (f : Bool → Bucket n → Prop) (w : ∀ c, Rule (f c)) :
    Rule (fun b => ∀ c, f c b) :=
  ((w false).both (w true)).applyIff (by simp)

def visitRule (t : ℕ) (s : Site) : Rule (fun b : Bucket n => Visited (Event.tapes k b) t s) :=
  request n (fun y => (Event.path k y).site t=s)

def sentRule (t : ℕ) (s : Site) : Rule (fun b : Bucket n => Sent (Event.tapes k b) t s) :=
  request n (fun y => Sibling (Event.path k y) t=s)

def sendRule (t : ℕ) : Rule (fun b : Bucket n => GoodSend (Event.tapes k b) (Event.path k x)
    (Event.digits ∘ b) (Event.digits x) t) :=
  request n (fun y => Sibling (Event.path k y) t=Sibling (Event.path k x) t ∧
    Event.digits x t ≤ Event.digits y t)

def shallowRule (t : ℕ) : Rule (fun b : Bucket n =>
    Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∨
    Immediate (Event.tapes k b) (Event.path k x) t) :=
  let s := Sibling (Event.path k x) t
  ((visitRule k n (t+1) s).either (sendRule k n x t)).either
    (Rule.bits n (fun c b => ∃ a, Pair ((Event.path k (b a)).site (t+1)) (step s c))
      (fun c => request n (fun y => Pair ((Event.path k y).site (t+1)) (step s c))))

def joinedRule : ∀ (h t : ℕ) (s : Site), Rule (fun b : Bucket n =>
    Joined (Event.tapes k b) h t s)
  | 0,t,s => (visitRule k n t s).applyIff (by simp [Contacts.Joined])
  | h+1,t,s => (Rule.bits n (fun c b => Joined (Event.tapes k b) h (t+1) (step s c) ∨
      Sent (Event.tapes k b) t (step s c))
      (fun c => (joinedRule h (t+1) (step s c)).either (sentRule k n t (step s c)))).applyIff
      (by intro b;rw [Contacts.Joined])

def validRule (t : ℕ) : Rule (fun b : Bucket n => Event.valid k b x t) :=
  (joinedRule k n (45-t) (t+1) (Sibling (Event.path k x) t)).either (sendRule k n x t)

#print axioms shallowRule
#print axioms validRule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
