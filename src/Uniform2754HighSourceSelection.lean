import Uniform2754HighSourceActions
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) (n : ℕ) (x : Ticket)
def guardRule : Rule (fun b : Bucket n => Guard (Event.terminal k ∘ b) (Event.terminal k x)) :=
  let E := Event.terminal k x
  (request n (fun y => GuardS (Event.terminal k y) E)).both
    ((request n (fun y => GuardT (Event.terminal k y) E)).both
      ((request n (fun y => GuardR (Event.terminal k y) E)).either
        (Rule.bits n (fun c b => ∃ a, GuardX (Event.terminal k (b a)) E c)
          (fun c => request n (fun y => GuardX (Event.terminal k y) E c)))))

def priorRule (i : ℕ) := Rule.every (List.range i) _ (shallowRule k n x)
def allValidRule := Rule.every (List.range 44) _ (validRule k n x)

def firstRule (i : ℕ) (hi : i<44) : Rule (fun b : Bucket n =>
    First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i) :=
  ((priorRule k n x i).both (shallowRule k n x i).flip).applyIff (by
    intro b
    simp only [First,hi,List.mem_range]
    tauto)

def deepRule (i : ℕ) (hi : i<44) : Rule (fun b : Bucket n => deepAt i k n b x) :=
  (((allValidRule k n x).both (guardRule k n x)).both (firstRule k n x i hi)).applyIff
    (by intro b;simp only [List.mem_range,deepAt,Event.regular])
#print axioms deepRule
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
