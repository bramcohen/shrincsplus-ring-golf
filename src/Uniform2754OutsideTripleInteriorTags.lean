import Uniform2754OutsideTripleDepleteWholeProbe
import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Cover _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

/-- Eight probes start at 16+128i. Apart from these eight large intervals
each token can hit at most one of the probes. -/
def interiorTag (e : Token) : Fin 16 :=
  if e=(0,0) then 0 else if e=(0,1) then 1 else
  if e=(1,0) then 2 else if e=(1,1) then 3 else if e=(1,2) then 4 else
  if e=(2,1) then 5 else if e=(2,2) then 6 else if e=(2,3) then 7 else
  ⟨8+min 7 ((reach e-17)/128),by omega⟩

def tagHits (t : Fin 16) (b : Fin 8) : Bool :=
  match t.val with
  | 0 => b.val < 4
  | 1 => 4 ≤ b.val
  | 2 => b.val < 2
  | 3 => 2 ≤ b.val && b.val < 6
  | 4 => 6 ≤ b.val
  | 5 => 1 ≤ b.val && b.val < 3
  | 6 => 3 ≤ b.val && b.val < 5
  | 7 => 5 ≤ b.val && b.val < 7
  | _ => b.val + 8 == t.val

theorem interiorTokenCheck : tokens.all (fun e =>
    decide (∀ i : Fin 8, WholeHits (1+8*i.val) e → tagHits (interiorTag e) i = true)) = true :=
  by decide +kernel

def presentTag (a b c : Fin 16) (x : Fin 16) : Prop := a=x ∨ b=x ∨ c=x
instance (a b c x : Fin 16) : Decidable (presentTag a b c x) := by
  unfold presentTag; infer_instance

theorem interiorTagCheck : ∀ a b c : Fin 16,
    (∀ i : Fin 8, tagHits a i = true ∨ tagHits b i = true ∨ tagHits c i = true) →
      (presentTag a b c 0 ∧ presentTag a b c 1) ∨
        (presentTag a b c 0 ∨ presentTag a b c 2) ∧ presentTag a b c 3 ∧
        (presentTag a b c 1 ∨ presentTag a b c 4) :=
  by decide +kernel

#print axioms interiorTagCheck

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
