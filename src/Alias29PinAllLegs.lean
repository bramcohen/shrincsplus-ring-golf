import Alias29PinAllWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 4000000
def still4 : List Run := [.initial 0,.initial 1,.initial 2,.initial 3]
def new4 : List Run := [.visit 0,.visit 1,.visit 2,.visit 3,.send 0,.send 1,.send 2,.send 3,
  .joins 0 1,.joins 0 2,.joins 0 3,.joins 1 2,.joins 1 3,.joins 2 3]
def thru4 : List Run := [.joins 0 4,.joins 1 4,.joins 2 4,.joins 3 4]
def exits4 : List (Run × Bool) :=
  still4.map (fun r => (r,false)) ++ [(.initial 4,false),(.initial 4,true)]
abbrev Leg8 := Bool × Run × Run × Bool
def legs8 (central : Bool) : List Leg8 :=
  if central then
    still4.map (fun r => (false,r,.dark,false)) ++
    exits4.map (fun u => (false,.initial 4,u))
  else [(false,.dark,.dark,false),(true,.dark,.dark,false),(true,.dark,.dark,true)] ++
    new4.map (fun r => (true,r,.dark,false)) ++
    (thru4.flatMap fun r => exits4.map fun u => (true,r,u)) ++
    new4.map (fun r => (true,.dark,r,false)) ++
    thru4.flatMap fun r => [(true,.dark,r,false),(true,.dark,r,true)]
def offset8 : Run → Run
  | .dark => .dark
  | .initial j => .initial (4+j)
  | .joins i j => .joins (4+i) (4+j)
  | .visit i => .visit (4+i)
  | .send i => .send (4+i)
def stitch8 : Run → Run → Run
  | .dark,r => offset8 r
  | .initial _,.initial j => .initial (4+j)
  | .joins i _,.initial j => .joins i (4+j)
  | r,_ => r
def combine8 (z : Leg8) : Pick8 := (z.1,stitch8 z.2.1 z.2.2.1,z.2.2.2)
def compatible8 (z : Leg8) : Prop :=
  let r := (combine8 z).2.1
  let a := z.2.1
  let b := z.2.2.1
  r.finalBit8-r.first8 = (min a.finalBit8 4-min a.first8 4)+(min b.finalBit8 4-min b.first8 4) ∧
  ∀ i : Fin 4, r.atSlot i.val=a.atSlot i.val ∧ r.atSlot (4+i.val)=b.atSlot i.val
instance (z : Leg8) : Decidable (compatible8 z) := by unfold compatible8;dsimp only;infer_instance
theorem legsOk : ∀ c : Bool, ∀ z ∈ legs8 c, compatible8 z := by decide +kernel
/-- Natural-number code of a run (tag, then two indices below 16). Only used to compare
the finitely many picks below: `List.Nodup.of_map` needs no injectivity proof, the
`Nodup` of the coded list is what is checked. -/
private def runCode : Run → ℕ
  | .dark => 0
  | .initial j => 1 + 5 * (j + 16 * 0)
  | .joins i j => 2 + 5 * (i + 16 * j)
  | .visit i => 3 + 5 * i
  | .send i => 4 + 5 * i

private def pickCode (z : Pick8) : ℕ :=
  (if z.1 then 1 else 0) + 2 * runCode z.2.1 + 2 * 1280 * (if z.2.2 then 1 else 0)

private theorem legsCodesUnique :
    ∀ c : Bool, (((legs8 c).map combine8).map pickCode).Nodup := by decide +kernel

theorem legsUnique : ∀ c : Bool, ((legs8 c).map combine8).Nodup :=
  fun c => List.Nodup.of_map pickCode (legsCodesUnique c)
#print axioms legsOk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
