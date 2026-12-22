import Uniform2754ChainOrderedProofNativeAfter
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



def jointSheetTotal (b : Fin 11) (u n bits : ℕ) (C : Switches) (P : PartialPage) (S : Sheet) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (Sparse.rounded n P S):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem jointFull (d : ℕ) {i : Fin 28} (eq : 4*b.val+c=p.val) (hc : c<4)
    (bits : ℕ) (C : Switches) (P : PartialPage) (S : Sheet) (hb : 8 ≤ b.val)
    (H : Ending.Invoice.Cert p b)
    (poolEq : S.other = (selectedSheet d p b c (Event.width k) (i.val+1)).other)
    (keptLe : ∀ a w, (selectedSheet d p b c (Event.width k) (i.val+1)).kept a w ≤ S.kept a w) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      jointSheetTotal b (Event.width k) (i.val+1) bits C P S) := by
  have hn : i.val+1 ≤ 28 := by omega
  have hd : 0 < Ending.Invoice.denominator (i.val+1) := by unfold Ending.Invoice.denominator;positivity
  have hu := widthOK k
  have pos : 0 < Mixed.Packed.scale (Event.width k) b.val (i.val+1)
      (Ending.Invoice.denominator (i.val+1)) := by
    have h := (limits b.val).1
    have hd' := Mixed.Packed.denPos hu b.val
    unfold Mixed.Packed.scale Mixed.denominator
    positivity
  let J := selected d (i.val+1) p
  let F := fun (_ : ℕ) r => Ending.Invoice.readyPool (i.val+1) p (i.val+1) r

  rw [jointSheetTotal,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a),Sparse.rounded]
  rw [selectedSheet,←Ending.slicedEq b c hb hc] at poolEq keptLe
  refine computeLower (k:=k) (i:=i) H.lo eq hc _ pos (Kernel.choices C)
    P (upperRows (i.val+1) P S) ?_ ?_
  · apply paysRaised
    rw [Kernel.lift,poolEq]
    exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  refine (upperPage hu hn (by omega) hc (J:=J) (V:=lowerBill k p b)
    (fun w _ => selectedBill d _ H hn w) F x y (Badges.raised h)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (keptLe x (Badges.boost w))

def jointDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44)
    (P : PartialPage) (S : Sheet) :=
  Late.scale k i * (Load.unitCap k *
    jointSheetTotal (blockAt p) (Event.width k) (i.val+1) bits C P S)

theorem jointAt (d bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44)
    (P : PartialPage) (S : Sheet) (hp : 32 ≤ p.val)
    (poolEq : S.other = (selectedSheet d p (blockAt p) (p.val%4) (Event.width k) (i.val+1)).other)
    (keptLe : ∀ a w, (selectedSheet d p (blockAt p) (p.val%4) (Event.width k) (i.val+1)).kept a w ≤ S.kept a w) :
    Late.direct p k i ≤ jointDirect bits k i C p P S := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  exact jointFull d eq hc bits C P S (by simp only [blockAt];omega)
    (Ending.Invoice.certified hp eq hc) poolEq keptLe
#print axioms jointAt
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
