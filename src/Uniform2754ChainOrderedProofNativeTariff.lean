import Uniform2754ChainOrderedProofNativeFreeze
import Uniform2754ChainPrefixProofEndCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



open Census.Packed

namespace Invoice
open Census (Group Tick)

def lag (p : Fin 44) := period p - (p.val+1)
def pooled (p : Fin 44) (a : Group) : Tick :=
  let L := lag p
  if a.1=5 then
    ⟨if p.val<40 then 2048-2048/2^L else 2048,if p.val<36 then 8-8/2^L else 0,2048/2^L,0⟩
  else if a.1=4 then ⟨if p.val<40 then 2048 else 2049,1,1,1⟩
  else ⟨if p.val<40 then 2048 else 2052,if p.val<36 then 8 else 16,4,8⟩

def detailed (p : Fin 44) (m : ℕ) (a : Group) : Tick :=
  let v := a.2
  let L := lag p
  if a.1=0 then
    ⟨2048,if p.val<36 then max (2*v) (2^(3-L)) else 16,0,if 7+L ≤ m then 2*v else 0⟩
  else if a.1=1 then
    ⟨2048,if p.val<36 then 2*v else if p.val<40 then 8 else 16,0,if 3+L ≤ m then 2*v else 0⟩
  else if a.1=2 then
    ⟨if p.val<40 then 2048 else 2048+v,if p.val<40 then 2*v else 8,v,2*v⟩
  else pooled p a

def check (p : Fin 44) (b : Fin 11) (x : Census.Offer) :=
  let b1 := 2+lag p
  let b2 := 6+lag p
  Census.coveredBy 2048 x (Census.menuRate 0 p.val (period p) 28 x) (pooled p (Census.coarse b.val x.1)) ∧
  Census.coveredBy 2048 x (Census.menuRate 0 p.val (period p) b1 x) (detailed p b1 (Census.grouped b.val true x.1)) ∧
  Census.coveredBy 2048 x (Census.menuRate 0 p.val (period p) b2 x) (detailed p b2 (Census.grouped b.val true x.1)) ∧
  Census.coveredBy 2048 x (Census.menuRate 0 p.val (period p) 28 x) (detailed p 28 (Census.grouped b.val true x.1))
instance (p : Fin 44) (b : Fin 11) : DecidablePred (check p b) := by
  intro x; unfold check; dsimp only; infer_instance

structure Cert (p : Fin 44) (b : Fin 11) : Prop where
  lo : 32 ≤ p.val
  lagBound : lag p ≤ 3
  degree : ∀ m∈ends p, m≤28
  tests : ∀ x∈Census.menuAt p.val, check p b x

theorem Cert.top (H : Cert p b) : UpperTicks p b (pooled p) := by
  intro m e
  have h : ∀ a, Below (Census.tick 2048 (Census.ceilingRates 0 p.val (period p) m (Census.coarse b.val) a))
      (pooled p a) := Census.freeze (fun x hx => (H.tests x hx).1) (H.degree _ e)
  refine ⟨h,?_⟩
  obtain ⟨ha,hb,hc,hd⟩ := h (4,1)
  unfold Below
  refine ⟨ha.trans ?_,hb.trans ?_,hc.trans ?_,hd.trans ?_⟩ <;>
    simp [pooled] <;> split_ifs <;> omega

theorem Cert.merged (H : Cert p b) {m : ℕ} (e : m∈ends p) (a : Group) :
    Below (Census.tick 2048 (Census.ceilingRates 0 p.val (period p) m (Census.grouped b.val true) a))
      (detailed p m a) := by
  have gl := H.lagBound
  by_cases h : m≤2+lag p
  · have eq : detailed p m a=detailed p (2+lag p) a := by
      simp only [detailed,if_neg (show ¬7+lag p ≤ m by omega),if_neg (show ¬3+lag p ≤ m by omega),if_neg (show ¬7+lag p ≤ 2+lag p by omega),if_neg (show ¬3+lag p ≤ 2+lag p by omega)]
    rw [eq]
    exact Census.freeze (fun x hx => (H.tests x hx).2.1) h a
  by_cases l : m≤6+lag p
  · have eq : detailed p m a=detailed p (6+lag p) a := by
      simp only [detailed,if_neg (show ¬7+lag p ≤ m by omega),if_pos (show 3+lag p ≤ m by omega),if_neg (show ¬7+lag p ≤ 6+lag p by omega),if_pos (show 3+lag p ≤ 6+lag p by omega)]
    rw [eq]
    exact Census.freeze (fun x hx => (H.tests x hx).2.2.1) l a
  have eq : detailed p m a=detailed p 28 a := by
    simp only [detailed,if_pos (show 7+lag p ≤ m by omega),if_pos (show 3+lag p ≤ m by omega),
      if_pos (show 7+lag p ≤ 28 by omega),if_pos (show 3+lag p ≤ 28 by omega)]
  rw [eq]
  exact Census.freeze (fun x hx => (H.tests x hx).2.2.2) (H.degree _ e) a

def denominator (n : ℕ) := 2^72*2048^n
def coarse (n r : ℕ) (p : Fin 44) : TailTable := fun _ a c =>
  Census.Packed.quick 28 28 640 (Code (pooled p) n c (coarseCount n r a c)) (Bundle (2^72) p (2^640))

theorem Cert.coarseBill (H : Cert p b) (hi : n≤28) {r : ℕ} (hw : w.x+w.y+w.z≤r)
    (cap : ∀ c R, c+R≤n → (Code (pooled p) n c R).foldr
      (Census.Packed.advance 28 1) (Bundle (2^72) p 1)<2^640) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (coarse n r p) (denominator n)) := by
  apply stableExit H.lo hi (by decide : 0<2^72) H.degree H.top hw cap
  intro m a c hc R
  simp only [bill,flagged,denominator,coarse,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl
#print axioms Cert.coarseBill
#print axioms Cert.merged
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
