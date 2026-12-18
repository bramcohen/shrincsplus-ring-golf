import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536
abbrev PopulationQ5 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumnQ5 (q : Nat) (f : PopulationQ5) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


def setupU16Q5 : Setup := ⟨16,5,1,1,Cube16B1.data,Cube16B7.data⟩
theorem testU16Q5 : (List.range 6).all setupU16Q5.test = true := by decide +kernel
theorem massU16Q5 : (List.range 6).all (fun j => (List.range (5+1)).all
    (fitsColumnQ5 5 (fun k x y z a b t => setupU16Q5.state j k x y z a b t + setupU16Q5.old j k))) = true := by
  decide +kernel
def setupU32Q5 : Setup := ⟨32,5,1,1,Cube32B1.data,Cube16B7.data⟩
theorem testU32Q5 : (List.range 6).all setupU32Q5.test = true := by decide +kernel
theorem massU32Q5 : (List.range 6).all (fun j => (List.range (5+1)).all
    (fitsColumnQ5 5 (fun k x y z a b t => setupU32Q5.state j k x y z a b t + setupU32Q5.old j k))) = true := by
  decide +kernel
def setupU64Q5 : Setup := ⟨64,5,1,1,Cube64B1.data,Cube16B7.data⟩
theorem testU64Q5 : (List.range 6).all setupU64Q5.test = true := by decide +kernel
theorem massU64Q5 : (List.range 6).all (fun j => (List.range (5+1)).all
    (fitsColumnQ5 5 (fun k x y z a b t => setupU64Q5.state j k x y z a b t + setupU64Q5.old j k))) = true := by
  decide +kernel
#print axioms massU64Q5
end WarmCore.Intake.Light.RadiusSmall

