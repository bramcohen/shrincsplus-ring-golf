import Uniform2754ChainPrefixProofReady
import Uniform2754ChainPrefixProofSparseLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
def switched (P : PartialPage) (S : Sheet) : Sheet :=
  { S with kept := fun i w =>
    if (P.kept i w).isSome then S.kept i w else S.other i w.k (w.x+w.y+w.z) }

def allowPool (P : PartialPage) : PartialPage :=
  { P with kept := fun i w =>
    if (P.kept i w).isSome then P.kept i w else P.other i w.k (w.x+w.y+w.z) }

theorem allowPoolOK {P : PartialPage} {S : Sheet} (h : Checks P S) :
    Checks (allowPool P) (switched P S) := by
  refine ⟨?_,h.right⟩
  intro i w
  simp only [allowPool,switched]
  split
  · exact h.left i w
  exact h.right i _ _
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

theorem pricedMin (p : Fin 44) (k : Fin 3) (i : Fin 28)
    (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4) (merge : Bool)
    (Q : ℕ → Scalar) (B : ℕ → Price) (C : Cuts)
    (rows : Detailed (Event.width k) (i.val+1) b Q B C)
    (pool : Pooled (Event.width k) (i.val+1) b B)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (B b.val))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      min (groupedLast k p b c merge a e g) (coarseLast k p b c a e g) ≤ Q b.val a e w) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k * starting (Event.width k) (i.val+1) false (Q 0)) := by
  let V := totalBill (n:=i.val+1) k p (grouped b.val merge)
  let W := totalBill (n:=i.val+1) k p (coarse b.val)
  rw [directTotal]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Late.scale Load.commonPrice Load.common;positivity)
  refine Mixed.Coarse.nativeCost (Nat.succ_pos _) hc (deepTotal eq) (fun g => min (V g) (W g))
    (fun _ => le_min (positiveTotal ..) (positiveTotal ..))
    (eitherPaid (coveredTotal lo eq hc _) (coveredTotal lo eq hc _)) Q B C rows pool ?_ ?_
  · intro a e g w r h l t
    exact (lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=W)
      (fun _ => min_le_right ..) a e g).trans (cap a e g w r h l t)

  intro a e g w tr
  refine le_trans (le_min ?_ ?_) (last a e g w tr)
  · exact lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=V) (fun _ => min_le_left ..) a e g
  exact lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=W) (fun _ => min_le_right ..) a e g

theorem terminalMin {i : Fin 28} {s : ℕ} (P : PartialPage) (S : Sheet)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s (Kernel.lift S).pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c true a e g ≤ decode s (Kernel.lift S).detailed a e (Badges.boost w))
    (a e : Bool) (g : Fin (i.val+1) → Paired.Status) (w : Window) (tr : Mixed.Tracks b.val g w) :
    min (groupedLast k p b c true a e g) (coarseLast k p b c a e g) ≤
      decode s (Kernel.lift (switched P S)).detailed a e (Badges.boost w) := by
  simp only [decode,Kernel.lift,detailTable,Sparse.switched]
  split
  · exact min_le_of_left_le (last a e g w tr)
  have t := Badges.raised tr
  have sz := t.size
  rw [Fintype.card_fin] at sz
  exact min_le_of_right_le (cap a e g (Badges.boost w)
    ((Badges.boost w).x+(Badges.boost w).y+(Badges.boost w).z) t le_rfl (by omega))

theorem computeSwitched {i : Fin 28} (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (s : ℕ) (hs : 0<s) (C : Cuts) (P : PartialPage) (S : Sheet)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s (Kernel.lift S).pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      groupedLast k p b c true a e g ≤ decode s (Kernel.lift S).detailed a e (Badges.boost w)) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      ((startBoosted (Event.width k) (i.val+1) b C (Kernel.lift (switched P S)) : ℚ) /
        ((Event.width k:ℚ)^(i.val+1)*s))) := by
  let T := Kernel.lift (switched P S)
  let F := Badges.book (Event.width k) (i.val+1) b C T
  have z : F b.val = Badges.compress T := by simp [F,Badges.book,Badges.back]
  have chk := Badges.checked (Event.width k) (i.val+1) b C T (widthOK k) s hs
  have h := Packed.realize (u:=Event.width k) (b:=b) (n:=i.val+1) (s:=s) (widthOK k)
    (fun a => (F a).detailed) (fun a => (F a).pooled) (Badges.cuts C) chk
  rw [startBoosted,←beginningEq]
  refine pricedMin p k i lo eq hc true (fun a => decode s (F a).detailed)
    (fun a => unpackPool s (F a).pooled) (Badges.cuts C) h.1 h.2 ?_ ?_
  · rw [z]; exact cap
  rw [z]
  exact terminalMin (i:=i) P S cap last

def switchedTotal (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) (P : PartialPage) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (switched P (readySheet p b c u n)):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem fullSwitched {i : Fin 28} (eq : 4*b.val+c=p.val) (hc : c<4)
    (bits : ℕ) (C : Switches) (P : PartialPage) (hb : 8 ≤ b.val) (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      switchedTotal p b c (Event.width k) (i.val+1) bits C P) := by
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
  rw [switchedTotal,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a),
    readySheet,←Ending.slicedEq b c hb hc]
  refine computeSwitched (k:=k) (i:=i) H.lo eq hc _ pos (Kernel.choices C)
    P (lastSheet (Event.width k) (i.val+1) b c J F (Ending.library 28 b c)) ?_ ?_
  · exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  exact upperPage hu hn (by omega) hc (J:=J) (V:=totalBill k p (grouped b.val true))
    (fun _ _ => H.readyBill le_rfl hn) F x y (Badges.raised h)

def switchedDirect (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage) :=
  Late.scale k i * (Load.unitCap k *
    switchedTotal p (blockAt p) (p.val%4) (Event.width k) (i.val+1) bits C P)

theorem switchedAt (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage)
    (hp : 32 ≤ p.val) : Late.direct p k i ≤ switchedDirect bits k i C p P := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  exact fullSwitched eq hc bits C P (by simp only [blockAt];omega) (Ending.Invoice.certified hp eq hc)

#print axioms switchedAt
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

