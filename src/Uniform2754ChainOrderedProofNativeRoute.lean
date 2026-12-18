import Uniform2754ChainOrderedProofNativeAudit
import Uniform2754ChainOrderedProofNativeMoments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource



open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
namespace Moments


theorem pathsUnique (h cap n : ℕ) (l r : ℤ) : (routes h cap n l r).Nodup := by
  induction n generalizing l r with
  | zero => rw [routes];split <;> simp
  | succ n ih =>
    rw [routes]
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · split
      · exact (ih _ _).map (fun _ _ e => (List.cons.inj e).2)
      simp
    refine List.nodup_range.imp fun {i j} ne => ?_
    intro g e f
    dsimp only at e f
    split at e
    · split at f
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
        obtain ⟨b,_,eq⟩ := List.mem_map.mp f
        exact ne (congrArg Prod.fst (List.cons.inj eq).1.symm)
      simp at f
    simp at e

variable {A : Type} [CommSemiring A]

def walk (f : ℕ → ℕ → A) (g : List Tile) :=
  ∏ i : Fin g.length,f (g.length-1-i.val) (g.get i).1

theorem walkCons (f : ℕ → ℕ → A) (z : Tile) (g : List Tile) :
    walk f (z::g)=f g.length z.1*walk f g := by
  change (∏ i : Fin (g.length+1),f (g.length-i.val) ((z::g).get i).1)=_
  rw [Fin.prod_univ_succ,walk]
  simp only [Fin.val_zero,Nat.sub_zero,List.get_cons_zero,
    List.get_cons_succ',Fin.val_succ]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show g.length-(i.val+1)=g.length-1-i.val by omega]

def recurse (h cap : ℕ) (f : ℕ → ℕ → A) : ℕ → ℤ → ℤ → A
  | 0,_,r => if r=size h then 1 else 0
  | n+1,l,r => ∑ i∈range cap, if Cover.legal h l r i then
      f n i * recurse h cap f n r (R h i (tile h r i).2) else 0

private theorem collected (xs : List ℕ) (b : ℕ → List (List Tile)) (f : List Tile → A) :
    ((xs.flatMap b).map f).sum=(xs.map (fun i => ((b i).map f).sum)).sum := by
  induction xs <;> simp_all

theorem evaluateWalk (h cap : ℕ) (f : ℕ → ℕ → A) (n : ℕ) (l r : ℤ) :
    ((routes h cap n l r).map (walk f)).sum = recurse h cap f n l r := by
  induction n generalizing l r with
  | zero => rw [routes,recurse];split <;> simp [walk]
  | succ n ih =>
    rw [routes,recurse,collected, ←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    refine sum_congr rfl fun i _ => ?_
    by_cases hl : Cover.legal h l r i
    · simp only [if_pos hl,List.map_map,Function.comp_def,walkCons]
      rw [←ih,←List.sum_toFinset _ (pathsUnique ..),←List.sum_toFinset _ (pathsUnique ..),mul_sum]
      refine sum_congr rfl fun g hg => ?_
      rw [routeLen (List.mem_toFinset.mp hg)]
      rfl
    simp [hl]

def total (p : Fin 44) (d : ℕ) (f : ℕ → ℕ → A) :=
  recurse (span p.val) (min (span p.val) (d-1)) f d (-1) 0

theorem totalEq (p : Fin 44) (d : ℕ) (f : ℕ → ℕ → A) :
    total p d f=∑ g∈templates (span p.val) d,walk f g := by
  rw [templates,List.sum_toFinset _ (pathsUnique ..),evaluateWalk]
  rfl

def finalStep (f : ℕ → A) (r i : ℕ) := if r=0 then f i else 1

theorem lastEq (f : ℕ → A) (g : List Tile) (ne : g≠[]) :
    walk (finalStep f) g=f (generation g) := by
  induction g with
  | nil => contradiction
  | cons z g ih =>
    rw [walkCons]
    cases g with
    | nil => simp [walk,generation,finalStep]
    | cons y g =>
      rw [ih (by simp)]
      simp [generation,finalStep]

theorem atEnd (p : Fin 44) (d : ℕ) (f : ℕ → A) (hd : d≠0) :
    total p d (finalStep f) = ∑ g∈templates (span p.val) d,f (generation g) := by
  rw [totalEq]
  refine sum_congr rfl fun g hg => lastEq _ _ ?_
  have e : g.length=d := routeLen (List.mem_toFinset.mp hg)
  intro eq;rw [eq] at e;exact hd e.symm

def low (p : Fin 44) (d : ℕ) :=
  total p d (finalStep fun i =>
    (d.factorial:ℚ)*(if p.val<40 then Fourth.Batch40.offFee p i
      else Reentry.Uniform2754.HighSource.sizeFactor d))

def high (p : Fin 44) (d : ℕ) :=
  total p d (finalStep fun i =>
    (d.factorial:ℚ)*(if p.val<40 then Fourth.Batch40.carryPrice p i
      else Reentry.Uniform2754.HighSource.sizeFactor d * endRate p i))

theorem lowEq (p : Fin 44) (d : ℕ) (hd : d≠0) : first p d=low p d := by
  rw [first,low,atEnd p d _ hd]
  refine sum_congr rfl fun g hg => ?_
  rw [show g.length=d from routeLen (List.mem_toFinset.mp hg)]

theorem highEq (p : Fin 44) (d : ℕ) (hd : d≠0) : second p d=high p d := by
  rw [second,high,atEnd p d _ hd]
  refine sum_congr rfl fun g hg => ?_
  rw [show g.length=d from routeLen (List.mem_toFinset.mp hg)]

def lead (p : Fin 44) (i : ℕ) :=
  (if p=35 ∧ 0 < i then 1 else 2) * 2^(p.val+1+i-36)
def middle (p : Fin 44) (d B r i : ℕ) :=
  1 + 2^(10-(farAge p (d-1-r)-(i+(if r=0 then 1 else 0))))*B
def coded (p : Fin 44) (d B : ℕ) :=
  total p d (fun r i => finalStep (lead p) r i * middle p d B r i)

theorem codedEq (p : Fin 44) (d B : ℕ) (hd : d≠0) : evaluate p d B=coded p d B := by
  rw [evaluate,coded,totalEq]
  refine sum_congr rfl fun g hg => ?_
  have len : g.length=d := routeLen (List.mem_toFinset.mp hg)
  have ne : g≠[] := by intro eq;rw [eq] at len;exact hd len.symm
  have w := lastEq (lead p) g ne
  unfold walk at w
  rw [walk,prod_mul_distrib,w]
  refine congrArg (fun v => twice p g * v) ?_
  refine prod_congr rfl fun i _ => ?_
  have a : d-1-(g.length-1-i.val)=i.val := by omega
  have e : g.length-1-i.val=0 ↔ i.val+1=g.length := by omega
  simp only [adm,used,middle,a,e]
#print axioms lowEq
#print axioms highEq
#print axioms codedEq

end Moments
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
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


open Census.Moments

def feeSlots (p : Fin 44) (d q : ℕ) : ℚ :=
  let R := Census.Moments.coded p d 1+1
  (d.factorial:ℚ) * (((Census.Moments.coded p d R / R^q) % R:ℕ):ℚ) / (2*1024^q)

theorem feeSlotsEq (p : Fin 44) (d q : ℕ) (hd : d≠0) :
    feeSlots p d q=Census.Moments.vector p d q := by
  simp only [feeSlots,Census.Moments.vector,Census.Moments.codedEq _ _ _ hd]

def compact (p : Fin 44) (d a r : ℕ) : ℚ :=
  if p.val<36 then ∑ q∈range (d+1),feeSlots p d q * fastBase p a r q
  else if p.val<40 then Census.Moments.low p d * final4 a r + Census.Moments.high p d * final4 (a+1) r
  else if 4<a+r then 0
  else Census.Moments.low p d * Close.countPay a r + Census.Moments.high p d * Close.countPay (a+1) r

theorem compactEq (p : Fin 44) (d a r : ℕ) (hd : d≠0) :
    compact p d a r=Census.coefficient p d a r := by
  by_cases h : p.val<36
  · rw [←Census.Moments.fastEq]
    simp only [compact,Census.Moments.fast,if_pos h,feeSlotsEq p d _ hd]
  by_cases g : p.val<40
  · rw [←Census.Moments.fastEq]
    simp only [compact,Census.Moments.fast,if_neg h,if_pos g,Census.Moments.lowEq p d hd,Census.Moments.highEq p d hd]
  by_cases o : 4<a+r
  · rw [compact,if_neg h,if_neg g,if_pos o,Census.cut4 p d a r (by omega) o]
  rw [←Census.Moments.fastEq]
  simp only [compact,Census.Moments.fast,if_neg h,if_neg g,if_neg o,Census.Moments.lowEq p d hd,Census.Moments.highEq p d hd]

def scheduled (p : Fin 44) : Matrix := fun d a r => ⌈(2:ℚ)^72 * compact p d a r⌉₊

theorem scheduledOk (p : Fin 44) : Audited p (scheduled p) := by
  intro d hd a r _
  have e : 3≤d := by unfold degrees at hd; split at hd <;> exact (mem_Icc.mp hd).1
  simp only [scheduled,compactEq p d a r (by omega),Census.Packed.price,Nat.cast_pow,Nat.cast_ofNat]

theorem Cert.fineReady (H : Cert p b) (hi : n≤28) (w : Window) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (batch (scheduled p) p n w) (denominator n)) :=
  H.matrixBill (scheduledOk p) hi w

theorem Cert.poolReady (H : Cert p b) (hi : n≤28) {r : ℕ} (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (job p (scheduled p) n r) (denominator n)) :=
  H.jobBill (scheduledOk p) hi hw
#print axioms Cert.fineReady
#print axioms Cert.poolReady

theorem scheduledPair (p : Fin 44) {d : ℕ} (hd : d∈degrees p) :
    scheduled p d=Census.Packed.price (2^72) p d := by
  have e : 3≤d := by unfold degrees at hd; split at hd <;> exact (mem_Icc.mp hd).1
  funext a r
  simp only [scheduled,compactEq p d a r (by omega),Census.Packed.price,Nat.cast_pow,Nat.cast_ofNat]

theorem scheduledPool (p : Fin 44) (S : Finset ℕ) (sub : S⊆degrees p) (N B : ℕ) :
    pool N S (scheduled p) B=pool N S (Census.Packed.price (2^72) p) B := by
  unfold pool
  refine sum_congr rfl fun j hj => ?_
  rw [scheduledPair p (sub hj)]

theorem Cert.allFine (H : Cert p b) (n : ℕ) (w : Window) :
    fine n w p = batch (scheduled p) p n w := by
  rw [←H.fastEq]
  funext o a c
  refine sum_congr rfl fun i _ => ?_
  have h := scheduledPool p _ (filter_subset (fun j => bucket p j=i) (degrees p))
  simp only [accelerated,slab,degreeEq,h]

theorem Cert.allPooled (H : Cert p b) (n r : ℕ) :
    packed n r p = job p (scheduled p) n r := (jobEq H (scheduledOk p) n r).symm

#print axioms Cert.allFine
#print axioms Cert.allPooled

end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
