import Uniform2754ChainPrefixProofSparseFinish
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
def readyTotal (p : Fin 44) (b : Fin 11) (_c u n bits : ℕ) (C : Switches) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (Z p):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

def seed (u n bits : ℕ) (C : Switches) (p : Fin 44) :=
  runSheet u n (blockAt p) bits (sourceDeck n u) C
    (Z p) ((blockAt p).val-8)

theorem atEight (u n bits : ℕ) (C : Switches) (p : Fin 44) (hp : 32 ≤ p.val) :
    readyTotal Z p (blockAt p) (p.val%4) u n bits C =
      (Kernel.entry u n 8 bits (sourceDeck n u) C (seed Z u n bits C p):ℚ) /
        ((u:ℚ)^n * Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n)) := by
  have hb : 8 ≤ (blockAt p).val := by simp only [blockAt]; omega
  have eq := Kernel.align u n (blockAt p) bits (sourceDeck n u) C
    (Z p) 8 hb 8 le_rfl
  rw [show (blockAt p).val-(8 : Fin 11).val+8=(blockAt p).val from Nat.sub_add_cancel hb] at eq
  have sc : ∀ a : ℕ, 8 ≤ a → a < 11 → Mixed.Packed.scale u a n (Ending.Invoice.denominator n) =
      Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n) := by
    intro a ha hl
    have e : a=8 ∨ a=9 ∨ a=10 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  unfold readyTotal Kernel.entry seed
  rw [eq,sc _ hb (blockAt p).isLt]
  rfl

def combinedCharge (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) :=
  let u := Event.width k
  let n := i.val+1
  Late.scale k i * (Load.unitCap k *
    ((collected u n 8 bits (sourceDeck n u) C activeDates (seed Z u n bits C):ℚ) /
      ((u:ℚ)^n * Mixed.Packed.scale u 8 n (Ending.Invoice.denominator n))))

def readyDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) :=
  Late.scale k i * (Load.unitCap k *
    readyTotal Z p (blockAt p) (p.val%4) (Event.width k) (i.val+1) bits C)

theorem allDates (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches)
    (cover : ∀ p : Fin 44, 32 ≤ p.val → Late.direct p k i ≤ readyDirect Z bits k i C p) :
    (∑ p ∈ activeDates, Late.direct p k i) ≤ combinedCharge Z bits k i C := by
  let u := Event.width k
  let n := i.val+1
  have h := sumEntry u n 8 bits (sourceDeck n u) C (widthOK k)
    (fun a _ => sourceOK _ _ a) activeDates (seed Z u n bits C)
  have hh : 0 ≤ Late.scale k i := by unfold Late.scale Load.commonPrice Load.common; positivity
  refine le_trans (sum_le_sum (s:=activeDates) fun p hp =>
    cover p (mem_filter.mp hp).2) ?_
  unfold readyDirect combinedCharge
  simp only [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hh
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have e := sum_congr (show activeDates = activeDates from rfl)
    (fun p hp => atEight Z u n bits C p (mem_filter.mp hp).2)
  change (∑ p ∈ activeDates, readyTotal Z p (blockAt p) (p.val%4) u n bits C) ≤ _
  rw [e]
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

def docket (u n : ℕ) (A : ℕ → Deck) (C : Switches)
    (H : Fin 44 → PartialPage) (W : Fin 44 → Cache) (V : Cache) (amount : ℕ) : Prop :=
  (∀ p ∈ activeDates, Kernel.Sparse.Checks (H p) (Z p)) ∧
  (∀ p ∈ activeDates, audit u n (blockAt p) A C (W p) (H p) 0 ((blockAt p).val-8) = true) ∧
  audit u n 8 A C V (meetPage u n H W) 12 8 = true ∧
  Kernel.Sparse.opening u n (cached 8 V (meetPage u n H W) 8) = some amount

theorem docketOK {u n bits : ℕ} (hu : Width u) {A : ℕ → Deck} {C : Switches}
    (a : ∀ j, j < 11 → Agrees (A j) n u j)
    {H : Fin 44 → PartialPage} {W : Fin 44 → Cache} {V : Cache} {amount : ℕ}
    (h : docket Z u n A C H W V amount) :
    collected u n 8 bits (sourceDeck n u) C activeDates (seed Z u n bits C) = amount := by
  obtain ⟨pages,checks,batch,openingEq⟩ := h
  have start (p : Fin 44) (hp : p ∈ activeDates) :
      Kernel.Sparse.Checks (seedPage u n H W p) (seed Z u n bits C p) :=
    Kernel.Sparse.checkRun u n (blockAt p) bits A (sourceDeck n u) C hu
      (fun j hj => a j (hj.trans (blockAt p).isLt)) (fun j _ => sourceOK _ _ j)
      (pages p hp) _ (Nat.sub_le ..) (checks p hp)
  have m : Kernel.Sparse.Checks (meetPage u n H W) (Kernel.combined activeDates (seed Z u n bits C)) := by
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

theorem combinedCost (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches)
    (cover : ∀ p : Fin 44, 32 ≤ p.val → Late.direct p k i ≤ readyDirect Z bits k i C p) :
    (∑ p, Late.PooledRows.charge k i p) ≤
      combinedCharge Z bits k i C + ∑ p ∈ activeDates, residual k i p := by
  refine le_trans ?_ (add_le_add (allDates Z bits k i C cover) le_rfl)
  rw [←sum_add_distrib,activeDates,sum_filter]
  apply sum_le_sum
  intro p _
  unfold Late.PooledRows.charge residual
  split
  · rename_i h
    rw [←add_assoc]
    exact Late.jointCell p k i h
  exact le_rfl

#print axioms combinedCost
#print axioms docketOK
end Flexible
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

