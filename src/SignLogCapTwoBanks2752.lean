import SignLogCapOwnerAppend2752

/-! See docs/reduction/SignLogCapTwoBanks2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def TwoBanks (P : Word → Prop) (l : Tree) (p : Place) (s : MachineState) (b : Bool)
    (xs ys : List RowLabel) :=
  ∃ base ps ends alt qs peer, Planted P l p s b xs base ps ends ∧
    Planted P l p s (!b) ys alt qs peer ∧ ∀ i j, ends i ≠ peer j

def RootBanks (P : Word → Prop) (l : Tree) (p : Place) (xs ys : List RowLabel)
    (k : Nat) (s : MachineState) :=
  TwoBanks P l p s true (xs.take ((k+1)/2)) (ys.take (k/2))

variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt x : Word} {ps qs : Fin 128 → List Word}
    {ends peer : Fin 128 → Word} {k : Fin 128} {j : Nat}

theorem TwoBanks.swap (a : TwoBanks P l p s b xs ys) : TwoBanks P l p s (!b) ys xs := by
  obtain ⟨u,r,d,v,q,e,left,right,apart⟩ := a
  exact ⟨v,q,e,u,r,d,right,by simpa only [Bool.not_not] using left,fun i j => Ne.symm (apart j i)⟩

theorem TwoBanks.move (a : TwoBanks P l p s b xs ys) (pool : Pool P)
    (out : Boundary (.owner l) s t) (fixed : Fixed s t) : TwoBanks P l p t b xs ys := by
  obtain ⟨u,r,d,v,q,e,left,right,apart⟩ := a
  exact ⟨u,r,d,v,q,e,left.move pool out fixed,right.move pool out fixed,apart⟩

theorem TwoBanks.update (a : Planted P l p s b xs base (added ps k x) (moved ends k x))
    (opp : Planted P l p s (!b) ys alt qs peer)
    (apart : ∀ i j, ends i ≠ peer j) (space : ∀ i, peer i ≠ x+28) :
    TwoBanks P l p s b xs ys := by
  refine ⟨_,_,_,_,_,_,a,opp,?_⟩
  intro i r
  unfold moved
  split
  · exact Ne.symm (space r)
  · exact apart i r

theorem RootBanks.even : RootBanks P l p xs ys (2*j) s ↔
    TwoBanks P l p s true (xs.take j) (ys.take j) := by
  rw [RootBanks,show (2*j+1)/2 = j by omega,show 2*j/2 = j by omega]

theorem RootBanks.odd : RootBanks P l p xs ys (2*j+1) s ↔
    TwoBanks P l p s false (ys.take j) (xs.take (j+1)) := by
  rw [RootBanks,show (2*j+1+1)/2 = j+1 by omega,show (2*j+1)/2 = j by omega]
  exact ⟨fun a => a.swap,fun a => a.swap⟩

end Alias29.U2752.LogHeads.Bucket.Site
