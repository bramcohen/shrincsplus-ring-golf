import Uniform2754OrdinaryHistoryBucket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
 {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}
def bucketPair (v : Status) : Option Wide.Ticket → Option Wide.Ticket → Bool → ℚ
 | none,none => basicWeight v 1
 | none,some c => fee (32+c.d.val) c.j (options 8 c.j c.n) (bucketRate 8 (32+c.d.val+1+c.j) v)
 | some t,o => chain (28+t.d.val) t.j (options 8 t.j t.n) (bucketRate 7 (28+t.d.val+1+t.j) v) o
def bucketScore (_u : ℕ) (v : Status) (d : Fin 4) (far : Bool) (n : ℕ)
    (o : Option Wide.Ticket) (y : Bool) :=
 ∑ j ∈ depths far n,chain (28+d.val) j (allowed far j n)
   (bucketRate 7 (28+d.val+1+j) v) o y
def bucketRoot (_u : ℕ) (v : Status) (d : Fin 4) (o : Option Wide.Ticket) (y : Bool) :=
 chain (28+d.val) 0 {0} (bucketRate 7 (28+d.val+1+0) v) o y
def bucketRates {H : Type} [DecidableEq H] (U : Finset H) (v : H → Status) (_u : ℕ)
    (B : H → Option Wide.Ticket → Bool → ℚ) (o : Bids H) (j : H) :=
 if j ∈ U then B j (o.2 j) else bucketPair (v j) (o.1 j) (o.2 j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
