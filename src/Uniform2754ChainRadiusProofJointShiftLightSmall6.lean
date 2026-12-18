import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 350000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 65536
abbrev PopulationQ6 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

def fitsColumnQ6 (q : Nat) (f : PopulationQ6) (k : Nat) :=
  (List.range (q-k+1)).all fun x =>
    (List.range (q-k-x+1)).all fun y =>
      (List.range (min x 1+1)).all fun a =>
        (List.range (min y 1+1)).all fun b =>
          (List.range (q-k-x-y+1)).all fun z =>
            (List.range (min z 1+1)).all fun t =>
              decide (f k x y z a b t < 2^192)


def setupU16Q6 : Setup := ⟨16,6,1,883860568329288787424308,Cube16B1.data,Cube16B7.data⟩
theorem testU16Q6 : (List.range 6).all setupU16Q6.test = true := by decide +kernel
theorem massU16Q6 : (List.range 6).all (fun j => (List.range (6+1)).all
    (fitsColumnQ6 6 (fun k x y z a b t => setupU16Q6.state j k x y z a b t + setupU16Q6.old j k))) = true := by
  decide +kernel
def setupU32Q6 : Setup := ⟨32,6,1,3490304476107419736957059,Cube32B1.data,Cube16B7.data⟩
theorem testU32Q6 : (List.range 6).all setupU32Q6.test = true := by decide +kernel
theorem massU32Q6 : (List.range 6).all (fun j => (List.range (6+1)).all
    (fitsColumnQ6 6 (fun k x y z a b t => setupU32Q6.state j k x y z a b t + setupU32Q6.old j k))) = true := by
  decide +kernel
def setupU64Q6 : Setup := ⟨64,6,1,120237685562385002605649155,Cube64B1.data,Cube16B7.data⟩
theorem testU64Q6 : (List.range 6).all setupU64Q6.test = true := by decide +kernel
theorem massU64Q6 : (List.range 6).all (fun j => (List.range (6+1)).all
    (fitsColumnQ6 6 (fun k x y z a b t => setupU64Q6.state j k x y z a b t + setupU64Q6.old j k))) = true := by
  decide +kernel
#print axioms massU64Q6
end WarmCore.Intake.Light.RadiusSmall

