import Uniform2754HighSourceOrderedEventOrdProbeKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (a : ℕ) (pat : Pat) (p : Phase) (S : Res) (z : ℚ)

def cost (F : Pay) (n : ℕ) (m : Res) (c : Bool) : ℚ :=
  match p with
  | none => backward k a pat (fun r b => F (r,b)) n m c
  | some u => frontBack k a pat u (fun r b => F (r,b)) n m c

def offFormula (d : Fin 4) (f b r s : ℚ) : ℚ :=
  (1-3*f)*b + 2*f*(if p = some d then b else r) + f*s

theorem cost_step (F : Pay) (n : ℕ) (m : Res) (c : Bool) :
    let d : Fin 4 := ⟨3-n,by omega⟩
    let W := fun b => cost k a pat p F n (Function.update m d b)
    cost k a pat p F (n+1) m c = if c then (W true false + W (pat d) true)/2
      else offFormula p d (dailyRate k (a+d.val)) (W false false) (W true false) (W false true) := by
  cases p with
  | none => rfl
  | some u =>
    simp only [cost,frontBack,frontRow,offFormula,Option.some.injEq,eq_comm]

theorem off_probe (d : Fin 4) (A B C : ℚ) :
    offFormula p d (dailyRate k (a+d.val)) (A*B) (A*allowBit S d true*B) (A*C) =
      A*(stay k a p S d * B + dailyRate k (a+d.val) * C) := by
  have hh : stay k a p S d = (1-3*dailyRate k (a+d.val)) +
      2*dailyRate k (a+d.val)*(if p = some d then 1 else allowBit S d true) := by
    cases p with
    | none => exact (stay_plain k a S d).symm
    | some u => simpa only [Option.some.injEq,eq_comm] using (stay_front k a S d u).symm
  rw [hh,offFormula]
  split <;> ring

#print axioms off_probe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
