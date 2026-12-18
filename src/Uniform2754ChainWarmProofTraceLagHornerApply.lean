import Uniform2754ChainWarmProofTraceLagHorner
import Uniform2754ChainWarmProofTraceLagKernel
namespace WarmCore.Intake.Light.Lag.Horner
open WarmCore.Token
abbrev Schedule := Nat → Rows

def lane (q cap count a h k t : Nat) (Z : Schedule) : Nat :=
  let b := count-k-t
  let L := cap-k
  let e := b+(a-h)
  let at0 := step q*(b+(L+1)*e)
  let word := (((Z k).getD t []).getD h 0)
  (word >>> at0) % (1 <<< step q)

def applyPrices (q cap count a h p : Nat) (F : Nat → Nat → Nat) (Z : Schedule) :=
  accumulate (fun k => accumulate (fun t =>
    F (count-k) t * (((lane q cap count a h k t Z) >>> (width*p)) % (1 <<< width)))
    (count-k+1)) (count+1)
