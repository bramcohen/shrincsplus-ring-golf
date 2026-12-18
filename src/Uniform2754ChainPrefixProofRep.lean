import Uniform2754ChainPrefixProofPacketBack
import Uniform2754ChainPrefixProofPacketPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]



open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse


open Mixed


open Mixed.Packed


open Mixed.Ending



open Mixed.Ending.Invoice (Cert)



open Mixed.Kernel

def repWidth (u a : ℕ) := if a=1 then u else 16
def repBlock (a : ℕ) := if a<2 then a else if a<8 then 2 else 8

open _root_.Alias29

theorem groupedPrice (u a : ℕ) (ha : a<11) :
    Kernel.matrix u a = Kernel.matrix (repWidth u a) (repBlock a) := by
  let v := repWidth u a
  let b := repBlock a
  have hr : FastRows.radix a = FastRows.radix b := by unfold b;interval_cases a <;> rfl
  have hc : FastRows.cap a = FastRows.cap b := by unfold b;interval_cases a <;> rfl
  have hl : FastRows.lookup a = FastRows.lookup b := by unfold b;interval_cases a <;> rfl
  have hs : PairLite.starts u a = PairLite.starts v b := by unfold v b;interval_cases a <;> rfl
  have cnt : FastRows.cnt a = FastRows.cnt b := by
    funext x y z w
    simp only [FastRows.cnt,FastRows.chunk,FastRows.packed,hl,hr]
  have fm : FastEnd.fastMass a = FastEnd.fastMass b := by
    funext x y z w
    simp only [FastEnd.fastMass,FastEnd.projChunk,FastEnd.projectAll,hl,hr,hc]
  have tm : PairLite.calcTerm u a = PairLite.calcTerm v b := by
    funext k n q R m x y z w
    simp only [PairLite.calcTerm,PairLite.offer0,PairLite.offer1,PairLite.offer2,
      PairLite.offer3,PairLite.reserve,PairLite.center,hs,cnt,hr,hc]
  have g : PairLite.gathered u a = PairLite.gathered v b := by
    funext n j R T L m d
    simp only [PairLite.gathered,PairLite.summed,PairLite.freeAt,PairLite.totalCost,tm,
      PairLite.calcOrient,PairLite.center,hr,hc,cnt,fm]
    <;> rfl
  funext e l R T L i o tag
  simp only [Kernel.matrix,Kernel.quoted,g]
  <;> rfl

theorem groupedDeck (n u a : ℕ) (ha : a<11) :
    sourceDeck n u a = sourceDeck n (repWidth u a) (repBlock a) := by
  funext e l i o t
  simp only [sourceDeck,Kernel.slab,Kernel.radixFor,groupedPrice u a ha]

#print axioms groupedDeck
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
