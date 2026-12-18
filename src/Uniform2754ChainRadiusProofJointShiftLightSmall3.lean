import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536
abbrev PopulationQ3 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumnQ3 (q : Nat) (f : PopulationQ3) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


def setupU16Q3 : Setup := ⟨16,3,1,1,Cube16B1.data,Cube16B7.data⟩
theorem testU16Q3 : (List.range 6).all setupU16Q3.test = true := by decide +kernel
theorem massU16Q3 : (List.range 6).all (fun j => (List.range (3+1)).all
    (fitsColumnQ3 3 (fun k x y z a b t => setupU16Q3.state j k x y z a b t + setupU16Q3.old j k))) = true := by
  decide +kernel
def setupU32Q3 : Setup := ⟨32,3,1,1,Cube32B1.data,Cube16B7.data⟩
theorem testU32Q3 : (List.range 6).all setupU32Q3.test = true := by decide +kernel
theorem massU32Q3 : (List.range 6).all (fun j => (List.range (3+1)).all
    (fitsColumnQ3 3 (fun k x y z a b t => setupU32Q3.state j k x y z a b t + setupU32Q3.old j k))) = true := by
  decide +kernel
def setupU64Q3 : Setup := ⟨64,3,1,1,Cube64B1.data,Cube16B7.data⟩
theorem testU64Q3 : (List.range 6).all setupU64Q3.test = true := by decide +kernel
theorem massU64Q3 : (List.range 6).all (fun j => (List.range (3+1)).all
    (fitsColumnQ3 3 (fun k x y z a b t => setupU64Q3.state j k x y z a b t + setupU64Q3.old j k))) = true := by
  decide +kernel
#print axioms massU64Q3
end WarmCore.Intake.Light.RadiusSmall

