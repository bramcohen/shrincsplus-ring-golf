import Uniform2754ChainPrefixProofSparseRun
import Uniform2754ChainPrefixProofPooledPrice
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


open Kernel.Sparse

def seedPage (u n : ℕ) (H : Fin 44 → PartialPage) (W : Fin 44 → Cache) (p : Fin 44) :=
  cached (blockAt p) (W p) (H p) ((blockAt p).val-8)

def allTwelve : List (Fin 44) := [32,33,34,35,36,37,38,39,40,41,42,43]
theorem twelveSet : allTwelve.toFinset = activeDates := by
  ext p
  simp only [allTwelve,activeDates,List.mem_toFinset,List.mem_cons,List.not_mem_nil,
    or_false,Finset.mem_filter,mem_univ,true_and]
  omega

def meetPage (u n : ℕ) (H : Fin 44 → PartialPage) (W : Fin 44 → Cache) :=
  merge allTwelve (seedPage u n H W)

def docket (u n : ℕ) (A : ℕ → Deck) (C : Switches)
    (H : Fin 44 → PartialPage) (W : Fin 44 → Cache) (V : Cache) (amount : ℕ) : Prop :=
  (∀ p ∈ activeDates, Kernel.Sparse.Checks (H p) (readySheet p (blockAt p) (p.val%4) u n)) ∧
  (∀ p ∈ activeDates, audit u n (blockAt p) A C (W p) (H p) 0 ((blockAt p).val-8) = true) ∧
  audit u n 8 A C V (meetPage u n H W) 12 8 = true ∧
  Kernel.Sparse.opening u n (cached 8 V (meetPage u n H W) 8) = some amount

theorem docketOK {u n bits : ℕ} (hu : Width u) {A : ℕ → Deck} {C : Switches}
    (a : ∀ j, j < 11 → Agrees (A j) n u j)
    {H : Fin 44 → PartialPage} {W : Fin 44 → Cache} {V : Cache} {amount : ℕ}
    (h : docket u n A C H W V amount) :
    collected u n 8 bits (sourceDeck n u) C activeDates (seed u n bits C) = amount := by
  obtain ⟨pages,checks,batch,openingEq⟩ := h
  have start (p : Fin 44) (hp : p ∈ activeDates) :
      Kernel.Sparse.Checks (seedPage u n H W p) (seed u n bits C p) :=
    Kernel.Sparse.checkRun u n (blockAt p) bits A (sourceDeck n u) C hu
      (fun j hj => a j (hj.trans (blockAt p).isLt)) (fun j _ => sourceOK _ _ j)
      (pages p hp) _ (Nat.sub_le ..) (checks p hp)
  have m : Kernel.Sparse.Checks (meetPage u n H W) (Kernel.combined activeDates (seed u n bits C)) := by
    rw [←twelveSet]
    exact Kernel.Sparse.mergeOK allTwelve (by decide) fun j hj =>
      start j (by rw [←twelveSet];exact List.mem_toFinset.mpr hj)
  have last := Kernel.Sparse.checkBatched u n 8 bits A (sourceDeck n u) C hu
    (fun j hj => a j (hj.trans (8 : Fin 11).isLt)) (fun j _ => sourceOK _ _ j)
    m 12 8 le_rfl batch
  unfold collected
  have card : activeDates.card = 12 := by rw [←twelveSet];decide
  rw [card]
  exact Kernel.Sparse.openingOK last u n _ openingEq

#print axioms docketOK
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
