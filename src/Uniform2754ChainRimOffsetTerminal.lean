import Uniform2754ChainRimOffsetMatrix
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


namespace PackedRow.Adjusted
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}


open Wide.History2754.Draws

variable {h : Clear g r b}

variable {p : H → Run}
local notation "CO" => Assignment.common (Choice.plain ∘ p) b
local notation "AF" => Cohorts.moved 7 g p



local notation "X" => freshSix (p:=p) (b:=b) g
local notation "F" => flaggedSix (p:=p) (b:=b) g
local notation "L" => subsetOf (p:=p) (b:=b) (old d g)
local notation "M" => subsetOf (p:=p) (b:=b) (flagged d g)


def terminal (q : ℕ) (d : Fin 4) (seven eight : Marked)
    (sent act live late hit c7 z7 c8 z8 : ℕ) : Cell :=
  let count := seven.base.lit + sent
  let C := q - (count + act)
  let R := count - eight.base.lit
  let a := eight.base.two - late
  let f := eight.two - hit
  let y := min (C - a) (oldBound d (eight.base.three-c8) (seven.base.three-c7))
  let l := min y (oldBound d (eight.three-z8) (seven.three-z7))
  let ctx : Context := ⟨q,C,R,q-live,q-live-C+a,live,2,five C a f y l⟩
  let on := eight.base.lit+act
  ⟨ctx,if on ≤ 5 then on else min q (blockLimit on),count*(2^(d.val+1)-2),
   fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2)⟩





end PackedRow.Adjusted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
