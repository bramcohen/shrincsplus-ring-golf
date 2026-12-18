import Uniform2754ChainOrderedProofNativeSwitch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse

def ceilRow (P : PartialPage) (i : Bool) (k : ℕ) : ℕ → ℕ → ℕ
  | r,0 => r
  | r,t+1 => if (P.other i k r).isSome then r else ceilRow P i k (r+1) t

theorem ceilBounds (P : PartialPage) (i : Bool) (k r t : ℕ) :
    r ≤ ceilRow P i k r t ∧ ceilRow P i k r t ≤ r+t := by
  induction t generalizing r with
  | zero => simp [ceilRow]
  | succ t ih =>
    rw [ceilRow]
    have h := ih (r+1)
    split <;> omega

def upperRows (n : ℕ) (P : PartialPage) (S : Sheet) : Sheet :=
  { S with other := fun i k r => S.other i k (ceilRow P i k r (n-k-r)) }

def partialUpper (n : ℕ) (P : PartialPage) : PartialPage :=
  { P with other := fun i k r => P.other i k (ceilRow P i k r (n-k-r)) }

def rounded (n : ℕ) (P : PartialPage) (S : Sheet) : Sheet :=
  switched P (upperRows n P S)

def allowRounded (n : ℕ) (P : PartialPage) : PartialPage :=
  allowPool (partialUpper n P)

theorem allowRoundedOK {P : PartialPage} {S : Sheet} (n : ℕ) (h : Checks P S) :
    Checks (allowRounded n P) (rounded n P S) := by
  have h' : Checks (partialUpper n P) (upperRows n P S) :=
    ⟨h.left,fun i k r => h.right i k (ceilRow P i k r (n-k-r))⟩
  exact allowPoolOK h'

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse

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



theorem paysRaised {n s : ℕ} {S : Sheet} (P : PartialPage)
    {L : Paired.Local (Fin n)} (h : Controls n b.val L (unpackPool s (Kernel.lift S).pooled)) :
    Controls n b.val L (unpackPool s (Kernel.lift (upperRows n P S)).pooled) := by
  intro i e g w r tr lo hi
  have z := ceilBounds P i w.k r (n-w.k-r)
  exact h i e g w (ceilRow P i w.k r (n-w.k-r)) tr (lo.trans z.1) (by omega)

def roundedTotal (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) (P : PartialPage) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (Sparse.rounded n P (readySheet p b c u n)):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem fullRounded {i : Fin 28} (eq : 4*b.val+c=p.val) (hc : c<4)
    (bits : ℕ) (C : Switches) (P : PartialPage) (hb : 8 ≤ b.val) (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      roundedTotal p b c (Event.width k) (i.val+1) bits C P) := by
  have hn : i.val+1 ≤ 28 := by omega
  have hd : 0 < Ending.Invoice.denominator (i.val+1) := by unfold Ending.Invoice.denominator;positivity
  have hu := widthOK k
  have pos : 0 < Mixed.Packed.scale (Event.width k) b.val (i.val+1)
      (Ending.Invoice.denominator (i.val+1)) := by
    have h := (limits b.val).1
    have hd' := Mixed.Packed.denPos hu b.val
    unfold Mixed.Packed.scale Mixed.denominator
    positivity
  let J := fun w => Ending.Invoice.ready (i.val+1) p (i.val+1) w
  let F := fun (_ : ℕ) r => Ending.Invoice.readyPool (i.val+1) p (i.val+1) r
  rw [roundedTotal,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a),
    Sparse.rounded,readySheet,←Ending.slicedEq b c hb hc]
  refine computeSwitched (k:=k) (i:=i) H.lo eq hc _ pos (Kernel.choices C)
    P (upperRows (i.val+1) P (lastSheet (Event.width k) (i.val+1) b c J F (Ending.library 28 b c))) ?_ ?_
  · apply paysRaised
    exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  exact upperPage hu hn (by omega) hc (J:=J) (V:=totalBill k p (grouped b.val true))
    (fun _ _ => H.readyBill le_rfl hn) F x y (Badges.raised h)

def roundedDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage) :=
  Late.scale k i * (Load.unitCap k *
    roundedTotal p (blockAt p) (p.val%4) (Event.width k) (i.val+1) bits C P)

theorem roundedAt (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage)
    (hp : 32 ≤ p.val) : Late.direct p k i ≤ roundedDirect bits k i C p P := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  exact fullRounded eq hc bits C P (by simp only [blockAt];omega) (Ending.Invoice.certified hp eq hc)

#print axioms roundedAt
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered


