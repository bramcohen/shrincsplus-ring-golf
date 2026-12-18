import Uniform2754ChainWarmProofTraceStream16Q10S5
namespace WarmCore.Intake.Light.Stream.Stream16Q10
set_option maxHeartbeats 180000000
set_option maxRecDepth 32000
abbrev Population := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumn (q : Nat) (f : Population) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


theorem smallAge0 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w0 k x y z a b t + d0 k)) = true := by
  decide +kernel
theorem smallAge1 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w1 k x y z a b t + d1 k)) = true := by
  decide +kernel
theorem smallAge2 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w2 k x y z a b t + d2 k)) = true := by
  decide +kernel
theorem smallAge3 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w3 k x y z a b t + d3 k)) = true := by
  decide +kernel
theorem smallAge4 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w4 k x y z a b t + d4 k)) = true := by
  decide +kernel
theorem smallAge5 : (List.range (s.q+1)).all
    (fitsColumn s.q (fun k x y z a b t => w5 k x y z a b t + d5 k)) = true := by
  decide +kernel
#print axioms smallAge5
end WarmCore.Intake.Light.Stream.Stream16Q10

