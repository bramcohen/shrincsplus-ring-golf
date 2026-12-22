import Uniform2754ChainOrderedProofNativeCeiling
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


/-- Price the choice of terminal presentation after observing the active total. -/
def lowerBill (k : Fin 3) (p : Fin 44) (b : Fin 11) (g : Fin n → Paired.Status) :=
  min (totalBill k p (grouped b.val true) g) (totalBill k p (coarse b.val) g)
def lowerLast (k : Fin 3) (p : Fin 44) (b : Fin 11) (c : ℕ) :=
  Native.last (n:=n) b c (Event.width k) (lowerBill k p b)

def blend (d : ℕ) (L R : TailTable) : TailTable := fun o a s =>
  if a<d then L o a s else R o a s

def selected (d n : ℕ) (p : Fin 44) (w : Window) :=
  blend d (Ending.Invoice.ready n p n w)
    (Ending.Invoice.readyPool n p n (w.x+w.y+w.z))

theorem selectedBill (d u : ℕ) (H : Cert p b) (hi : n≤28) (w : Window) :
    Dominates (n:=n) b u w (lowerBill k p b)
      (Ending.bill (selected d n p w) (Ending.Invoice.denominator n)) := by
  intro g tr f m l x pos
  simp only [Ending.bill,Ending.flagged,selected,blend,lowerBill]
  split
  · exact min_le_of_left_le (H.readyBill (k:=k) le_rfl hi g tr f m l x pos)
  exact min_le_of_right_le (H.readyPoolBill (k:=k) le_rfl hi le_rfl g tr f m l x pos)

theorem pricedLower (p : Fin 44) (k : Fin 3) (i : Fin 28)
    (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (Q : ℕ → Scalar) (B : ℕ → Price) (C : Cuts)
    (rows : Detailed (Event.width k) (i.val+1) b Q B C)
    (pool : Pooled (Event.width k) (i.val+1) b B)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (B b.val))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      lowerLast k p b c a e g ≤ Q b.val a e w) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k * starting (Event.width k) (i.val+1) false (Q 0)) := by
  let V := totalBill (n:=i.val+1) k p (grouped b.val true)
  let W := totalBill (n:=i.val+1) k p (coarse b.val)
  rw [directTotal]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold Late.scale Load.commonPrice Load.common;positivity)
  refine Mixed.Coarse.nativeCost (Nat.succ_pos _) hc (deepTotal eq) (fun g => min (V g) (W g))
    (fun _ => le_min (positiveTotal ..) (positiveTotal ..))
    (eitherPaid (coveredTotal lo eq hc _) (coveredTotal lo eq hc _)) Q B C rows pool ?_ ?_
  · intro a e g w r h l t
    exact (lastMono _ _ _ (V:=fun g => min (V g) (W g)) (W:=W)
      (fun _ => min_le_right ..) a e g).trans (cap a e g w r h l t)

  exact last

theorem terminalLower {i : Fin 28} {s : ℕ} (P : PartialPage) (S : Sheet)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s (Kernel.lift S).pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      lowerLast k p b c a e g ≤ decode s (Kernel.lift S).detailed a e (Badges.boost w))
    (a e : Bool) (g : Fin (i.val+1) → Paired.Status) (w : Window) (tr : Mixed.Tracks b.val g w) :
    lowerLast k p b c a e g ≤
      decode s (Kernel.lift (switched P S)).detailed a e (Badges.boost w) := by
  simp only [decode,Kernel.lift,detailTable,Sparse.switched]
  split
  · exact last a e g w tr
  have t := Badges.raised tr
  have sz := t.size
  rw [Fintype.card_fin] at sz
  exact (lastMono b c (Event.width k) (V:=lowerBill k p b)
    (W:=totalBill k p (coarse b.val)) (fun _ => min_le_right ..) a e g).trans
    (cap a e g (Badges.boost w)
    ((Badges.boost w).x+(Badges.boost w).y+(Badges.boost w).z) t le_rfl (by omega))

theorem computeLower {i : Fin 28} (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (s : ℕ) (hs : 0<s) (C : Cuts) (P : PartialPage) (S : Sheet)
    (cap : Controls (i.val+1) b.val (coarseLast k p b c) (unpackPool s (Kernel.lift S).pooled))
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      lowerLast k p b c a e g ≤ decode s (Kernel.lift S).detailed a e (Badges.boost w)) :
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
  refine pricedLower p k i lo eq hc (fun a => decode s (F a).detailed)
    (fun a => unpackPool s (F a).pooled) (Badges.cuts C) h.1 h.2 ?_ ?_
  · rw [z]; exact cap
  rw [z]
  exact terminalLower (i:=i) P S cap last

def selectedSheet (d : ℕ) (p : Fin 44) (b : Fin 11) (c u n : ℕ) :=
  lastSheet u n b c (selected d n p)
    (fun _ r => Ending.Invoice.readyPool n p n r) (Ending.sliced c)

def afterTotal (d : ℕ) (p : Fin 44) (b : Fin 11) (c u n bits : ℕ) (C : Switches) (P : PartialPage) :=
  (Kernel.entry u n b bits (sourceDeck n u) C (Sparse.rounded n P (selectedSheet d p b c u n)):ℚ) /
    ((u:ℚ)^n * Mixed.Packed.scale u b.val n (Ending.Invoice.denominator n))

theorem fullAfter (d : ℕ) {i : Fin 28} (eq : 4*b.val+c=p.val) (hc : c<4)
    (bits : ℕ) (C : Switches) (P : PartialPage) (hb : 8 ≤ b.val) (H : Ending.Invoice.Cert p b) :
    Late.direct p k i ≤ Late.scale k i * (Load.unitCap k *
      afterTotal d p b c (Event.width k) (i.val+1) bits C P) := by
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
  rw [afterTotal,←entryEq _ _ _ _ _ _ _ hu (fun a _ => sourceOK _ _ a),
    Sparse.rounded,selectedSheet,←Ending.slicedEq b c hb hc]
  refine computeLower (k:=k) (i:=i) H.lo eq hc _ pos (Kernel.choices C)
    P (upperRows (i.val+1) P (lastSheet (Event.width k) (i.val+1) b c J F (Ending.library 28 b c))) ?_ ?_
  · apply paysRaised
    exact upperPool hu hn (by omega) hc (F:=F) (V:=totalBill k p (coarse b.val))
      (fun _ _ h _ => H.readyPoolBill le_rfl hn h) J
  intro x y g w h
  exact upperPage hu hn (by omega) hc (J:=J) (V:=lowerBill k p b)
    (fun w _ => selectedBill d _ H hn w) F x y (Badges.raised h)

def afterDirect (d : ℕ) (bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage) :=
  Late.scale k i * (Load.unitCap k *
    afterTotal d p (blockAt p) (p.val%4) (Event.width k) (i.val+1) bits C P)

theorem afterAt (d bits : ℕ) (k : Fin 3) (i : Fin 28) (C : Switches) (p : Fin 44) (P : PartialPage)
    (hp : 32 ≤ p.val) : Late.direct p k i ≤ afterDirect d bits k i C p P := by
  have eq : 4*(blockAt p).val + p.val%4 = p.val := by simp only [blockAt];omega
  have hc : p.val%4 < 4 := by omega
  exact fullAfter d eq hc bits C P (by simp only [blockAt];omega) (Ending.Invoice.certified hp eq hc)

#print axioms afterAt
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
