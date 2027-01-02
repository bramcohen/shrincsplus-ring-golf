import LowerLeafLoop
import LowerFoldCost

/-! Charge the complete chain loop once for all plain and absorbing
digits. Only the four selected mark instructions per slot vary with
the caller's selected index. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LeafMark.Fold (total)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1000000

private theorem total_eq {f g : Nat → Nat} (h : ∀ i, f i = g i) (i n : Nat) :
    total f i n = total g i n := by rw [funext h]

private theorem add_total (a : Nat) (f : Nat → Nat) (i n : Nat) :
    total (fun j => a + f j) i n = a*n + total f i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_succ]; omega

private theorem total_zeros (i n : Nat) : total (fun _ => 0) i n = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [total,ih]

private theorem split_total (f : Nat → Nat) (i n k : Nat) :
    total f i (n+k) = total f i n + total f (i+n) k := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_add,total,ih,total,show i+1+n = i+n.succ by omega,Nat.add_assoc]

private theorem delayed (p : Nat) (f : Nat → Nat) :
    total (fun d => if d < p then 0 else f (d-p)) 0 (p+9) = total f 0 9 := by
  let g := fun d => if d < p then 0 else f (d-p)
  have skip (n i : Nat) (b : i+n = p) : total g i n = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [total,ih (i+1) (by omega)]
      simp only [g,if_pos (by omega : i < p),Nat.add_zero]
  have tail (n i : Nat) : total g (p+i) n = total f i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [total,total,Nat.add_assoc,ih]
      simp [g]
  change total g _ _ = _
  rw [split_total,skip _ _ (Nat.zero_add _),Nat.zero_add,Nat.zero_add]
  exact tail 9 0

private theorem mixed (p r a b c : Nat) (f : Nat → Nat → Nat) (g : Nat → Nat)
    (hg : ∀ i, g i = total (f i) 0 r) :
    total (fun d => a + (total (fun k => b + (if d < p then 0 else f (d-p) k)) 0 r + c))
      0 (p+9) = (a + b*r + c)*(p+9) + total g 0 9 := by
  rw [← delayed p g,← add_total]
  apply total_eq
  intro d
  rw [add_total]
  by_cases h : d < p
  · simp only [if_pos h,total_zeros]
    omega
  · simp only [if_neg h,hg]
    change a + (b*r + total (f (d-p)) 0 r + c) = a + b*r + c + total (f (d-p)) 0 r
    omega

def stepPrice (l : Layer) (flag : Word) (n : Nat) :=
  (20 + 46*n + (saveCost flag + 22)*rounds l + (saveCost flag + 10))*chains l +
    LowerFold.variant l 17927 15009
def cyclePrice (l : Layer) (flag : Word) (n : Nat) :=
  (23 + 67*n + (saveCost flag + 154)*rounds l + (saveCost flag + 13))*chains l +
    LowerFold.variant l 20750 17238

theorem loop_price (l : Layer) (flag : Word) (n : Nat) :
    loopSteps l flag n = stepPrice l flag n ∧ loopCycles l flag n = cyclePrice l flag n := by
  have r : rounds l = LowerFold.rounds l := by cases l <;> rfl
  constructor
  · have q := mixed (plain l) (rounds l) (20+46*n) (saveCost flag+22) (saveCost flag+10)
      (LowerFold.steps l) (LowerFold.chainSteps l) (by intro i; rw [r]; rfl)
    rw [(LowerFold.totals l).1] at q
    rw [← show _ = stepPrice l flag n from q]
    apply total_eq
    intro d
    unfold chainSteps bodySteps roundSteps foldSteps
    omega
  · have q := mixed (plain l) (rounds l) (23+67*n) (saveCost flag+154) (saveCost flag+13)
      (LowerFold.cycles l) (LowerFold.chainCycles l) (by intro i; rw [r]; rfl)
    rw [(LowerFold.totals l).2] at q
    rw [← show _ = cyclePrice l flag n from q]
    apply total_eq
    intro d
    unfold chainCycles bodyCycles roundCycles foldCycles
    omega

def surcharge (l : Layer) := 4 * (width l * chains l)

theorem selected_cost (l : Layer) (flag : Word) (n : Nat) :
    loopCycles l flag n = cyclePrice l 1 n + (if flag = 0 then surcharge l else 0) := by
  rw [(loop_price l flag n).2]
  by_cases hit : flag = 0
  · cases l <;> simp [cyclePrice,surcharge,rounds,saveCost,hit,width,chains,plain] <;> omega
  · have nz : flag ≠ 0#64 := hit
    simp [cyclePrice,saveCost,nz]

end Alias29.U2752.LowerLeaf
