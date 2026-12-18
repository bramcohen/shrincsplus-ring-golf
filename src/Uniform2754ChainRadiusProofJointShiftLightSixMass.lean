import Uniform2754ChainRadiusProofJointShiftLightSmall6
namespace WarmCore.Intake.Light.RadiusSmall
set_option maxHeartbeats 300000000
set_option maxRecDepth 60000
set_option Elab.async false
def countSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => countSum f n + f n

def byFollower (q : Nat) (f : PopulationQ6) (k : Nat) :=
  countSum (fun x =>
    countSum (fun y =>
      countSum (fun z =>
        countSum (fun a =>
          countSum (fun b =>
            countSum (fun c => f k x y z a b c) (min z 1+1)) (min y 1+1)) (min x 1+1))
          (q-k-x-y+1)) (q-k-x+1)) (q-k+1)

def atSix (S : Setup) :=
  byFollower 6 (fun k x y z a b c => S.state 6 k x y z a b c + S.old 6 k)

def first16 : Nat → Nat
  | 0 => 7039155928968922062966884171156179526
  | 1 => 709213920397115132592731126185775211
  | 2 => 17862403848185028931433967403433129
  | 3 => 42025031152652575903015900585808
  | 4 => 37118993856493608546692409337
  | 5 => 22046901709928770753569295
  | 6 => 2035798746333526162454
  | _ => 0

theorem firstOK16 : (List.range 7).all (fun k => decide (atSix setupU16Q6 k = first16 k)) = true := by
  decide +kernel
#print axioms firstOK16

def first32 : Nat → Nat
  | 0 => 1663231516747596281661910124215128685
  | 1 => 167483136156293661049568815608023784
  | 2 => 4216837767467262749385455554331101
  | 3 => 9910747225850660484301329702371
  | 4 => 9015545584897279519469372335
  | 5 => 23569308921836050823862307
  | 6 => 478577727182784847094
  | _ => 0

theorem firstOK32 : (List.range 7).all (fun k => decide (atSix setupU32Q6 k = first32 k)) = true := by
  decide +kernel
#print axioms firstOK32

def first64 : Nat → Nat
  | 0 => 448236889827526575781780933554374311
  | 1 => 45118948743091710843121956316476797
  | 2 => 1135845479620096770410847511940831
  | 3 => 2700946499882868268590339593843
  | 4 => 4247039290503891494689847053
  | 5 => 6336413112548733778219005
  | 6 => 128656055921245236700
  | _ => 0

theorem firstOK64 : (List.range 7).all (fun k => decide (atSix setupU64Q6 k = first64 k)) = true := by
  decide +kernel
#print axioms firstOK64
end WarmCore.Intake.Light.RadiusSmall
