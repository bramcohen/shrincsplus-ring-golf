import Uniform2754ChainOrderedProofNativeExtraFull
import Uniform2754ChainOrderedProofNativeCapped
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {p : Fin 44} {b : Fin 11}
open Census.Packed
namespace Invoice
open Census (Group Tick)


open Census.Moments _root_.Alias29.FastEnd.Extra
theorem forceIndex (i : ℕ) (f : ℕ → ℚ) : reduceNat i f=f i := by
  unfold reduceNat
  rw [Nat.add_comm 1]

def end29 (a b : ℕ) := reduceNat a fun i => reduceNat b fun j =>
  (_root_.Alias29.FastEnd.Extra.result i j:ℚ) / Reentry.Partial.fullDen8 i j

def base29 (p : Fin 44) (a r q : ℕ) :=
  let D := (2:ℚ)^(36-(p.val+1))
  (end29 (a+1) (r+q)+(D-1)*(end29 a (r+q)+(1/2^8)*end29 a (r+1+q))) / D
def early29 (p : Fin 44) (P : ℕ → ℕ×ℕ) : Matrix := fun d a r =>
  ⌈(2:ℚ)^72 * (∑ q∈range (d+1),earlySlot (P d) d q * base29 p a r q)⌉₊

theorem early29Eq : early29=earlyTable := by
  funext p P d a r
  simp only [early29,earlyTable,base29,fastBase,end29,final8,forceIndex,_root_.Alias29.FastEnd.Extra.resultEq]

def levels (p : Fin 44) : Matrix :=
  match p.val with
  | 32 => early29 32 pair33
  | 33 => early29 33 pair34
  | 34 => early29 34 pair35
  | 35 => early29 35 pair36
  | _ => cached p

theorem levelsEq (p : Fin 44) : levels p = cached p := by
  unfold levels
  rw [early29Eq]
  split <;> first | rfl | (rename_i e; unfold cached; rw [e]; rfl)

theorem levelsOk (p : Fin 44) (lo : 32≤p.val) : Audited p (levels p) := by
  rw [levelsEq];exact cachedOk p lo

def tableAt (N : ℕ) (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, readAt N (blockPanel N ((degrees p).filter (fun j => bucket p j=i)) (levels p))
    (shape (detailed p (peak p i)) n w o a c)

def poolAt (N : ℕ) (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  readAt N (blockPanel N (degrees p) (levels p)) (Code (pooled p) n c (coarseCount n r a c))

theorem tableEq (H : Cert p b) (N n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤N) (top : N≤28) :
    tableAt N p n w o a c=fine n w p o a c := by
  rw [←narrowEq H N n w o a c h hi top]
  simp only [tableAt,narrow,levelsEq]

theorem poolEq (H : Cert p b) (N n r : ℕ) (o : Bool) (a c : ℕ)
    (h : c≤n) (hi : n≤N) (top : N≤28) : poolAt N p n r o a c=packed n r p o a c := by
  rw [←joinedEq H N n r o a c h hi top]
  simp only [poolAt,joined,levelsEq]

variable {N n u : ℕ} {w : Window} {k : Fin 3}

theorem Cert.tableBill (H : Cert p b) (hi : n≤N) (top : N≤28) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (tableAt N p n w) (denominator n)) := by
  intro g tr f m l x pos
  obtain ⟨s,t,S,_⟩ := histogram (tally tr x pos) true
  have ht := totals S
  have hc := S.center
  have hx := S.x
  have hy := S.y
  simp only [Single.projectedWindow] at hc hx hy
  have cap : w.x + max (engaged (picked x)).card (stays (picked x)) ≤ n := by omega
  simp only [bill,flagged,tableEq H N n w _ _ _ cap hi top]
  exact H.fineBill (k:=k) g tr f m l x pos

theorem Cert.poolBill (H : Cert p b) (hi : n≤N) (top : N≤28) {r : ℕ}
    (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (poolAt N p n r) (denominator n)) := by
  intro g tr f m l x pos
  obtain ⟨s,t,S,_⟩ := histogram (tally tr x pos) true
  have ht := totals S
  have hc := S.center
  simp only [Single.projectedWindow] at hc
  have cap : stays (picked x) ≤ n := by omega
  simp only [bill,flagged,poolEq H N n r _ _ _ cap hi top]
  exact H.packedBill (k:=k) (hi.trans top) hw g tr f m l x pos
set_option maxHeartbeats 16000000 in
theorem edgeCheck : Census.Packed.price (2^72) 32 3 0 25 =
    0x28e1c4e6e9737696eda58a4756d194c37ff2c613dacac819bb4af := by
  rw [←levelsOk 32 (by decide) 3 (by decide) 0 25 (by decide)]
  decide +kernel

#print axioms edgeCheck
#print axioms Cert.tableBill
#print axioms Cert.poolBill
#print axioms levelsOk
#print axioms tableEq
#print axioms poolEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
