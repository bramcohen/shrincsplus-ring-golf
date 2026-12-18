import Uniform2754ChainRepairGapLoadCheck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
def mass16 (c : ℕ) (g : Status) (p : Option Bool) (r : Choice) :=
  if p=band g r ∧ (r.shape=.dark ∨
    (r.shape.first ≤ c ∧ ((r.shape.atSlot 3).live=true ∨ r.shape.finalBit ≤ c+1))) then
    if r.shape=.dark then 16 else
      (r.shape.atom 1).copies*r.radius*
        if (r.shape.atSlot 3).live=true then 2^(3-c) else 1
  else 0

def cash (c : ℕ) (g : Status) (p : Option Bool) (l : List Choice) :=
  (l.map (mass16 c g p)).sum

theorem measured (c b : ℕ) (g : Status) (p : Option Bool) (r : Choice) :
    shortRaw b c g p r = (mass16 c g p r : ℚ)/16 := by
  rw [shortRaw,mass16,Masks.ind,admits,basePrice,prepaid]
  rw [show 4*b+4-(4*b+c+1)=3-c by omega]
  by_cases e : p=band g r <;> by_cases h : r.shape=.dark <;> by_cases t : r.shape.first ≤ c <;> by_cases l : (r.shape.atSlot 3).live=true <;> by_cases v : r.shape.finalBit ≤ c+1 <;> simp [e,h,t,l,v] <;> ring

theorem inactive : ∀ c : Fin 4, cash c.val .centered none (rootRuns.map Choice.plain) ≤ 16 := by
  decide +kernel

def exits (t : ℕ) :=
  (Run.dark :: (activeRuns t false ++ activeRuns t true)).map Choice.plain

theorem unlabelled : ∀ c : Fin 4,∀ t : Fin 5,∀ d : Option Bool,
    cash c.val .pending d (exits t.val) ≤ if d=none then 16 else 128 := by
  decide +kernel

theorem labelled : ∀ c i : Fin 4,∀ a o : Bool,
    cash c.val .pending (some (side i)) (Choice.reserved i.val o a) ≤ if o then 128 else 48 := by
  decide +kernel
#print axioms measured
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
