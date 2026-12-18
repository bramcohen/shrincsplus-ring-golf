import Uniform2754ChainWarmProofTraceLagPower
namespace WarmCore.Intake.Light.Lag

def moment (B : Cube) (q d count a h : Nat) (R : List (Point × Nat)) (r y radix : Nat) :=
  (R.map (fun v => v.2 * earlyPack (radix^r) y q d count a h (packet B count r radix) v.1)).sum
