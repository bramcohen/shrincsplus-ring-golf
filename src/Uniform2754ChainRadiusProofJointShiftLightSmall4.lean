import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536
abbrev PopulationQ4 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumnQ4 (q : Nat) (f : PopulationQ4) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


def setupU16Q4 : Setup := ⟨16,4,1,1,Cube16B1.data,Cube16B7.data⟩
theorem testU16Q4 : (List.range 6).all setupU16Q4.test = true := by decide +kernel
theorem massU16Q4 : (List.range 6).all (fun j => (List.range (4+1)).all
    (fitsColumnQ4 4 (fun k x y z a b t => setupU16Q4.state j k x y z a b t + setupU16Q4.old j k))) = true := by
  decide +kernel
def setupU32Q4 : Setup := ⟨32,4,1,1,Cube32B1.data,Cube16B7.data⟩
theorem testU32Q4 : (List.range 6).all setupU32Q4.test = true := by decide +kernel
theorem massU32Q4 : (List.range 6).all (fun j => (List.range (4+1)).all
    (fitsColumnQ4 4 (fun k x y z a b t => setupU32Q4.state j k x y z a b t + setupU32Q4.old j k))) = true := by
  decide +kernel
def setupU64Q4 : Setup := ⟨64,4,1,1,Cube64B1.data,Cube16B7.data⟩
theorem testU64Q4 : (List.range 6).all setupU64Q4.test = true := by decide +kernel
theorem massU64Q4 : (List.range 6).all (fun j => (List.range (4+1)).all
    (fitsColumnQ4 4 (fun k x y z a b t => setupU64Q4.state j k x y z a b t + setupU64Q4.old j k))) = true := by
  decide +kernel
#print axioms massU64Q4
end WarmCore.Intake.Light.RadiusSmall

