import Uniform2754ChainRimPure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

def fine (q z total limit : ℕ) (v : Fin 4 → Prop)
    (rule : Rules) (n : ℕ) :=
  let tail := stackList ceilingDepth (fun i => floorDue q z i total) rule n
    (([0,1,2,3] : List (Fin 4)).filter (fun i => decide (v i)))
  match Wide.History2754.firstLoss v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,v j → j=i) then
      stList (ceilingDepth i) (catalogue i (ceilingDepth i)) (rule i) n
        (Draws.ceiling (ceilingDepth i) (catalogue i (ceilingDepth i))) (floorDue q z i limit)
    else tail
  | none => tail

theorem fineBound (q z : ℕ) (b : H → Run) (x : Row H 8) (rule : Rules) (n : ℕ) :
    Emits (Assignment.offered ceilingDepth (fineSlots b x))
      (quoteFine q z b x rule n)
      (fine q z (Fintype.card H) (fineLimit b) (fun i => i ∈ maskOf 8 (Choice.plain ∘ b) x) rule n) := by
  have v : (fun i => i ∈ maskOf 8 (Choice.plain ∘ b) x) = Wide.deficient b 8 x := by
    funext i
    simp [maskOf,Wide.deficient,Function.comp_def]
  have tail := stackBound ceilingDepth (fun i => floorDue q z i (Fintype.card H)) rule n
    (lateSlots b x [0,1,2,3])
  have fr (v' : Fin 4 → Prop) (eq : v' = Wide.deficient b 8 x) :
      Emits (Assignment.offered ceilingDepth (fineSlots b x))
        (quoteFine q z b x rule n) (fine q z (Fintype.card H) (fineLimit b) v' rule n) := by
    subst v'
    unfold quoteFine fineSlots fine
    cases Wide.History2754.firstLoss (Wide.deficient b 8 x) [0,1,2,3] with
    | none => exact tail
    | some i =>
      dsimp only
      split
      · rw [Assignment.offered,Assignment.offered,union_empty]
        exact stBound _ _ _ _ _ _
      exact tail
  exact fr _ v

def oneMask (ctx : Context) (q z limit : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) (shift : Bool) (ns : List ℕ) :=
  stackList (fun _ => 8) debits s.early s.fuel7 (earlySlots m d [0,1,2,3]) fun a =>
    fine q z ctx.load limit (fun i => i ∈ v) s.late s.fuel8 fun l =>
      PackedRow.finalPrice ctx d shift ns a l

def run (ctx : Context) (q limit withheldCount : ℕ) (debits : Fin 4 → ℕ)
    (d : Fin 4) (m v : Mask) (s : Selection) :=
  let z := Ordinary2754.cap q
  scList s.first s.depth 254 (Ordinary2754.Second.need q z (28+d.val+1) 512 - withheldCount)
    (oneMask ctx q z limit debits d m v s false) +
  scList s.first s.depth 254 (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-withheldCount)
    (oneMask ctx q z limit debits d m v s true)

#print axioms fineBound
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}
theorem realized [Fact _root_.Uniform2754.WarmReplay] (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    (q : ℕ) (m : Mask) (s : Selection) (x : Row H 8) :
    atRow q d m r b s (netPlain u d g r b) (netShift u d g r b) x ≤
      run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m (maskOf 8 (Choice.plain ∘ b) x) s := by
  unfold atRow contest run
  dsimp only
  apply add_le_add
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).1
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).2

theorem tariffsFromRun [Fact _root_.Uniform2754.WarmReplay] (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    {q : ℕ} {m : Mask} {s : Selection} {f : Mask → ℚ}
    (bound : ∀ v,run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m v s ≤ max 0 (f v)) :
    Tariffs u q d m g r b s f :=
  ⟨netPlain u d g r b,netShift u d g r b,fun _ _ _ _ _ => ⟨le_rfl,le_rfl⟩,
    fun x => (realized p hu dom size fresh0 q m s x).trans (bound _)⟩

#print axioms tariffsFromRun
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
