import Uniform2754ChainPrefixProofIndexRun
import Uniform2754ChainPrefixProofFlexible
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


namespace Flexible
variable (Z : Fin 44 → Sheet)
def seedIndex (u n : ℕ) (H : Fin 44 → PartialPage) (W : Fin 44 → Index.Cache) (p : Fin 44) :=
  Index.cached (blockAt p) (W p) (H p) ((blockAt p).val-8)
def meetIndex (u n : ℕ) (H : Fin 44 → PartialPage) (W : Fin 44 → Index.Cache) :=
  merge allTwelve (seedIndex u n H W)

def indexDocket (u n N : ℕ) (A : ℕ → Deck) (C : Switches)
    (H : Fin 44 → PartialPage) (W : Fin 44 → Index.Cache) (V : Index.Cache) (amount : ℕ) : Prop :=
  (∀ p ∈ activeDates, Kernel.Sparse.Checks (H p) (Z p)) ∧
  (∀ p ∈ activeDates, Index.audit u n N (blockAt p) A C (W p) (H p) 0 ((blockAt p).val-8) = true) ∧
  Index.audit u n N 8 A C V (meetIndex u n H W) 12 8 = true ∧
  Kernel.Sparse.opening u n (Index.cached 8 V (meetIndex u n H W) 8) = some amount

theorem indexDocketOK {u n N bits : ℕ} (hu : Width u) (hn : n ≤ N) {A : ℕ → Deck} {C : Switches}
    (a : ∀ j, j < 11 → Agrees (A j) N u j)
    {H : Fin 44 → PartialPage} {W : Fin 44 → Index.Cache} {V : Index.Cache} {amount : ℕ}
    (h : indexDocket Z u n N A C H W V amount) :
    collected u n 8 bits (sourceDeck n u) C activeDates (seed Z u n bits C) = amount := by
  obtain ⟨pages,checks,batch,openingEq⟩ := h
  have start (p : Fin 44) (hp : p ∈ activeDates) :
      Kernel.Sparse.Checks (seedIndex u n H W p) (seed Z u n bits C p) :=
    Index.checkRun u n N (blockAt p) bits A (sourceDeck n u) C hu hn
      (fun j hj => a j (hj.trans (blockAt p).isLt)) (fun j _ => sourceOK _ _ j)
      (pages p hp) _ (Nat.sub_le ..) (checks p hp)
  have m : Kernel.Sparse.Checks (meetIndex u n H W) (Kernel.combined activeDates (seed Z u n bits C)) := by
    rw [←twelveSet]
    exact Kernel.Sparse.mergeOK allTwelve (by decide) fun j hj =>
      start j (by rw [←twelveSet];exact List.mem_toFinset.mpr hj)
  have last := Index.checkBatched u n N 8 bits A (sourceDeck n u) C hu hn
    (fun j hj => a j (hj.trans (8 : Fin 11).isLt)) (fun j _ => sourceOK _ _ j)
    m 12 8 le_rfl batch
  unfold collected
  have card : activeDates.card = 12 := by rw [←twelveSet];decide
  rw [card]
  exact Kernel.Sparse.openingOK last u n _ openingEq

#print axioms indexDocketOK
end Flexible
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

