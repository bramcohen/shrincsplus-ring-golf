import Uniform2754ChainPrefixProofPacketBack
import Uniform2754ChainPrefixProofUnconditional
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
def sourceDeck (n u a : ℕ) : Deck := fun e l i o t =>
  let z : Fin 3 := ⟨t%3,by omega⟩
  (radixFor u a e l (n-(e+l)) i o z,slab u a e l (n-(e+l)) i o z)

theorem sourceOK (n u a : ℕ) : Agrees (sourceDeck n u a) n u a := by
  intro e l _ i o t
  have et : (⟨t.val%3,by omega⟩ : Fin 3) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  simp only [sourceDeck,et]

def computed {N : ℕ} (p : Fin 44) (b : Fin 11) (u n bits : ℕ)
    (C : Switches) (A : Library N) :=
  let S := lastSheet u n b (p.val%4) (fun w => Ending.Invoice.fine n w p)
      (fun _ r => Ending.Invoice.packed n r p) A
  (Kernel.entry u n b bits (sourceDeck n u) C S:ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem computedEq {N : ℕ} (p : Fin 44) (b : Fin 11) (u n bits : ℕ)
    (C : Switches) (A : Library N) (hu : Width u) :
    result p b u n (Kernel.choices C) A = computed p b u n bits C A := by
  unfold result startBoosted pricedPage computed
  dsimp only
  rw [←terminalEq u n b (p.val%4),entryEq u n b bits (sourceDeck n u) C _ hu
     (fun a _ => sourceOK n u a)]

#print axioms computedEq
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
