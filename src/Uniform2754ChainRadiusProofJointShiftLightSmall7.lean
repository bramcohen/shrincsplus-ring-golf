import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536
abbrev PopulationQ7 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumnQ7 (q : Nat) (f : PopulationQ7) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


def setupU16Q7 : Setup := ⟨16,7,1,619144397053084145754763,Cube16B1.data,Cube16B7.data⟩
theorem testU16Q7 : (List.range 6).all setupU16Q7.test = true := by decide +kernel
theorem massU16Q7 : (List.range 6).all (fun j => (List.range (7+1)).all
    (fitsColumnQ7 7 (fun k x y z a b t => setupU16Q7.state j k x y z a b t + setupU16Q7.old j k))) = true := by
  decide +kernel
def setupU32Q7 : Setup := ⟨32,7,1,2221334299415852079228124,Cube32B1.data,Cube16B7.data⟩
theorem testU32Q7 : (List.range 6).all setupU32Q7.test = true := by decide +kernel
theorem massU32Q7 : (List.range 6).all (fun j => (List.range (7+1)).all
    (fitsColumnQ7 7 (fun k x y z a b t => setupU32Q7.state j k x y z a b t + setupU32Q7.old j k))) = true := by
  decide +kernel
def setupU64Q7 : Setup := ⟨64,7,1,75783512735982282178886361,Cube64B1.data,Cube16B7.data⟩
theorem testU64Q7 : (List.range 6).all setupU64Q7.test = true := by decide +kernel
theorem massU64Q7 : (List.range 6).all (fun j => (List.range (7+1)).all
    (fitsColumnQ7 7 (fun k x y z a b t => setupU64Q7.state j k x y z a b t + setupU64Q7.old j k))) = true := by
  decide +kernel
#print axioms massU64Q7
end WarmCore.Intake.Light.RadiusSmall

