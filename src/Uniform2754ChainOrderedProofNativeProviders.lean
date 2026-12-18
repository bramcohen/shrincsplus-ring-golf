import Uniform2754ChainOrderedProofNativeTariff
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


def head (a q : ℕ) : List Group := if q=1 then [] else [(a,q)]
def band (a d : ℕ) (h : List Group) : List Group := h ++ List.replicate (d-h.length) (a,1)
def raw (s t : ℕ → ℕ) : List Group :=
  band 0 (s 0) (head 0 (t 0)) ++ (band 1 (s 1) (head 1 (t 1)) ++
  (band 2 (s 2+s 3) (head 2 (t 2) ++ head 2 (t 3)) ++ List.replicate (s 4) (4,1))) ++
  List.replicate (s 5) (5,1)

theorem per (a d q : ℕ) : perAge d a q = (band a d (head a q) : Multiset Group) := by
  by_cases e : q=1
  · simp only [perAge,head,e,if_true,band,List.length_nil,List.nil_append,Nat.sub_zero];rfl
  · simp only [perAge,head,e,if_false,band,List.length_cons,List.length_nil,List.cons_append,List.nil_append];rfl

theorem combined (a d e : ℕ) (h l : List Group) (hd : h.length≤d) (he : l.length≤e) :
    (band a d h : Multiset Group) + (band a e l : Multiset Group) = band a (d+e) (h++l) := by
  unfold band
  rw [List.length_append,show d+e-(h.length+l.length)=d-h.length+(e-l.length) by omega,List.replicate_add]
  simp only [←Multiset.coe_add]
  ac_rfl

variable {s t : ℕ → ℕ} {v : Window}
theorem heads (ok : Allowed w v n s t) {i : ℕ} (hi : i<6) (a : ℕ) :
    (head a (t i)).length ≤ s i := by
  rcases ok.badges i (mem_range.mpr hi) with e|⟨_,d,_⟩
  · simp [head,e]
  · unfold head;split <;> simp <;> omega

theorem plain (ok : Allowed w v n s t) {i : ℕ} (hi : 4 ≤ i) (h : i<6) : t i=1 :=
  (ok.badges i (mem_range.mpr h)).resolve_right (fun q => by have l:=q.1;omega)

theorem rawEq (ok : Allowed w v n s t) : (raw s t : Multiset Group)=hist true s t := by
  have e4 := plain ok (i:=4) (by decide) (by decide)
  have e5 := plain ok (i:=5) (by decide) (by decide)
  have m (i a : ℕ) (e : (if i=3 then 2 else i)=a) :
      (perAge (s i) i (t i)).map (retag true)=band a (s i) (head a (t i)) := by
    subst a
    rw [per,Multiset.map_coe]
    by_cases h : i=3
    · subst i; by_cases g : t 3=1 <;> simp [band,head,retag,g]
    · by_cases g : t i=1 <;> simp [band,head,retag,h,g]
  unfold hist raw
  simp only [sum_range_succ,sum_range_zero,zero_add,Multiset.map_add]
  rw [m 0 0 rfl,m 1 1 rfl,m 2 2 rfl,m 3 2 rfl,m 4 4 rfl,m 5 5 rfl]
  simp only [←Multiset.coe_add]
  rw [←combined _ _ _ _ _ (heads ok (i:=2) (by decide) 2) (heads ok (i:=3) (by decide) 2)]
  simp only [e4,e5,band,head,if_true,List.length_nil,List.nil_append,Nat.sub_zero,←Multiset.coe_add]
  ac_rfl

theorem totals (ok : Allowed w v n s t) : s 0+s 1+(s 2+s 3)+s 4+s 5=n := by
  have h := ok.total
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  omega

theorem rawLen (ok : Allowed w v n s t) : (raw s t).length=n := by
  have h := totals ok
  have e0 := heads ok (i:=0) (by decide) 0
  have e1 := heads ok (i:=1) (by decide) 1
  have e2 := heads ok (i:=2) (by decide) 2
  have e3 := heads ok (i:=3) (by decide) 2
  simp only [raw,band,List.length_append,List.length_replicate]
  omega
#print axioms rawEq
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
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


def badges (t : ℕ) := if t=0 then 0 else 1
def strip (f : Group → Tick) (a D K : ℕ) :=
  List.replicate (min D K) (f (a,4)) ++ List.replicate (D-K) (f (a,1))

private theorem thr {x y z : Tick} (l : Below x y) (r : Below y z) : Below x z :=
  ⟨l.1.trans r.1,l.2.1.trans r.2.1,l.2.2.1.trans r.2.2.1,l.2.2.2.trans r.2.2.2⟩

theorem rep {a b : Tick} (t : Below a b) (r : ℕ) :
    List.Forall₂ Below (List.replicate r a) (List.replicate r b) := by
  induction r with
  | zero => exact .nil
  | succ _ ih => rw [List.replicate_succ,List.replicate_succ];exact .cons t ih

theorem cat {A B C D : List Tick} (h : List.Forall₂ Below A B) (k : List.Forall₂ Below C D) :
    List.Forall₂ Below (A++C) (B++D) := by
  induction h with
  | nil => exact k
  | cons t _ ih => exact .cons t ih

private theorem via {A B C : List Tick} (h : List.Forall₂ Below A B) (k : List.Forall₂ Below B C) :
    List.Forall₂ Below A C := by
  induction h generalizing C with
  | nil => cases k;exact .nil
  | cons t _ ih => cases k with | cons z v => exact .cons (thr t z) (ih v)

private theorem full {f : Group → Tick} {a d D K : ℕ} {z : Tick}
    (sz : d≤D) (idle : d<D → Below z (f (a,1))) (up : Below (f (a,1)) (f (a,4))) :
    List.Forall₂ Below (List.replicate d (f (a,1)) ++ List.replicate (D-d) z) (strip f a D K) := by
  apply via (B:=List.replicate D (f (a,1)))
  · have e : List.replicate D (f (a,1))=List.replicate d (f (a,1)) ++ List.replicate (D-d) (f (a,1)) := by
      rw [←List.replicate_add];congr 1;omega
    rw [e]
    apply cat (rep (belowSelf _) _)
    by_cases h : d<D
    · exact rep (idle h) _
    · simp only [show D-d=0 by omega,List.replicate_zero]; exact .nil
  · have e : List.replicate D (f (a,1))=List.replicate (min D K) (f (a,1)) ++ List.replicate (D-K) (f (a,1)) := by
      rw [←List.replicate_add];congr 1;omega
    rw [e]
    exact cat (rep up _) (rep (belowSelf _) _)

private theorem appendHigh {f : Group → Tick} {a d D K : ℕ} {z : Tick} {s : List Tick}
    (sz : d≤D) (idle : d<D → Below z (f (a,1))) (up : Below (f (a,1)) (f (a,4)))
    (len : s.length≤d) (cap : s.length≤K) (price : ∀ i∈s, Below i (f (a,4))) :
    List.Forall₂ Below ((s ++ List.replicate (d-s.length) (f (a,1))) ++
      List.replicate (D-d) z) (strip f a D K) := by
  induction s generalizing d D K with
  | nil => simp only [List.nil_append,List.length_nil,Nat.sub_zero];exact full sz idle up
  | cons x xs ih =>
    simp only [List.length_cons] at cap len
    have se : strip f a D K = f (a,4) :: strip f a (D-1) (K-1) := by
      unfold strip
      rw [show min D K=min (D-1) (K-1)+1 by omega, List.replicate_succ, List.cons_append,
        show D-K=D-1-(K-1) by omega]
    rw [se,List.cons_append,List.cons_append,List.length_cons,show d-(xs.length+1)=d-1-xs.length by omega,
      show D-d=D-1-(d-1) by omega]
    exact .cons (price x (by simp)) (ih (by omega) (fun e => idle (by omega)) (by omega)
      (by omega) (fun i hi => price i (by simp [hi])))

theorem bandLE {g f : Group → Tick} {a d D K : ℕ} {s : List Group}
    (own : ∀ i, Below (g i) (f i))
    (sz : d≤D) (idle : d<D → Below (f (4,1)) (f (a,1))) (up : Below (f (a,1)) (f (a,4)))
    (len : s.length≤d) (cap : s.length≤K) (price : ∀ i∈s, Below (f i) (f (a,4))) :
    List.Forall₂ Below ((band a d s).map g ++ List.replicate (D-d) (g (4,1))) (strip f a D K) := by
  unfold band
  simp only [List.map_append,List.map_replicate]
  rw [show d-s.length=d-(s.map g).length by simp]
  have self (xs : List Tick) : List.Forall₂ Below xs xs := by
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (belowSelf _) ih
  refine via (cat (cat (self _) (rep (own _) _)) (rep (own _) _)) ?_
  apply appendHigh sz idle up (by simpa using len) (by simpa using cap)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact thr (own _) (price x hx)
#print axioms bandLE
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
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


def shape (f : Group → Tick) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ) : List Tick :=
  let z := min (w.y+w.z) (n-w.x-(max a c))
  strip f 0 (a-c) (if o then 1 else 0) ++
   (strip f 1 w.x (badges w.tx) ++
    (strip f 2 z (badges w.ty + badges w.tz) ++ List.replicate (n-w.x-(max a c)-z) (f (4,1)))) ++
    List.replicate c (f (5,1))

def fine (n : ℕ) (w : Window) (p : Fin 44) : TailTable := fun o a c =>
   ∑ j ∈ ends p, Census.tickRun (Census.Packed.price (2^72) p j)
     (shape (detailed p j) n w o a c) j 0 0

variable {v : Window} {s t : ℕ → ℕ}

theorem capped {q i : ℕ} (hi : i≤2) (hq : q≤4) (p : Fin 44) (j : ℕ) :
    Below (detailed p j (i,q)) (detailed p j (i,4)) := by
  interval_cases i <;> simp [Below,detailed] <;> split_ifs <;> omega

theorem padded (p : Fin 44) (j : ℕ) :
    Below (detailed p j (4,1)) (detailed p j (2,1)) := by
  simp [Below,detailed,pooled] <;> split_ifs <;> omega

theorem header (ok : Allowed w v n s t) {i a : ℕ} (hi : i<6) (ha : a≤2) (j : ℕ) :
    ∀ u∈head a (t i), Below (detailed p j u) (detailed p j (a,4)) := by
  intro u hu
  unfold head at hu
  split at hu
  · simp at hu
  · obtain rfl := List.mem_singleton.mp hu
    apply capped ha
    rcases ok.badges i (mem_range.mpr hi) with h|⟨_,_,h,_⟩ <;> omega

theorem fee (ok : Allowed w v n s t) {i a : ℕ} (hi : i<6) :
    (head a (t i)).length≤badges (if i=0 then v.tx else if i=1 then v.ty else if i=2 then w.ty else w.tz) := by
  rcases ok.badges i (mem_range.mpr hi) with h|⟨_,_,h,hh⟩
  · simp [head,h]
  · unfold limit budget at hh
    unfold head badges
    split_ifs at * <;> simp_all <;> omega

theorem Cert.shapeLE (H : Cert p b) {a c j : ℕ} (hj : j ∈ ends p)
    (ok : Allowed w (Single.projectedWindow w n a c m) n s t) :
    List.Forall₂ Below ((raw s t).map
        (Census.tick 2048 ∘ Census.ceilingRates 0 p.val (period p) j (Census.grouped b.val true)))
      (shape (detailed p j) n w (decide (m ≠ ∅)) a c) := by
  let g := Census.tick 2048 ∘ Census.ceilingRates 0 p.val (period p) j (Census.grouped b.val true)
  let f := detailed p j
  have own (i : Group) : Below (g i) (f i) := H.merged hj i
  have same {d k i : ℕ} (hi : i≤2) {z : List Group} (len : z.length≤d)
      (hk : z.length≤k) (hs : ∀ x∈z, Below (f x) (f (i,4))) :
      List.Forall₂ Below ((band i d z).map g) (strip f i d k) := by
    simpa only [Nat.sub_self,List.replicate_zero,List.append_nil] using
      (bandLE own (le_refl d) (fun x => (lt_irrefl _ x).elim)
        (capped hi (by decide : 1≤4) p j) len hk hs)
  have c0 : s 5=c := ok.center
  have x0 : s 0=a-c := ok.x
  have y0 : s 1=w.x := ok.y
  have z0 : s 2 ≤ min w.y (n-w.x-a) := ok.z
  have z1 := ok.old
  have sz := totals ok
  have hf : (head 0 (t 0)).length≤(if decide (m ≠ ∅) then 1 else 0) := by
    have e := fee (a:=0) ok (i:=0) (by decide)
    by_cases h : m=∅ <;> simpa [Single.projectedWindow,badges,Finset.nonempty_iff_ne_empty,h] using e
  have hg : (head 1 (t 1)).length≤badges w.tx := fee ok (i:=1) (by decide)
  have hz : (head 2 (t 2) ++ head 2 (t 3)).length≤badges w.ty+badges w.tz := by
    rw [List.length_append]
    exact Nat.add_le_add (fee ok (i:=2) (by decide)) (fee ok (i:=3) (by decide))
  let z := min (w.y+w.z) (n-w.x-(max a c))
  have uz : s 2+s 3 ≤ z := by unfold z;omega
  have hr : s 4=z-(s 2+s 3)+(n-w.x-(max a c)-z) := by
    unfold z;omega
  simp only [raw,List.map_append,List.map_replicate,shape]
  rw [show strip (detailed p j) 0 (a-c) = strip (detailed p j) 0 (s 0) by rw [x0],
      show strip (detailed p j) 1 w.x = strip (detailed p j) 1 (s 1) by rw [y0],
      show List.replicate c (detailed p j (5,1)) = List.replicate (s 5) (detailed p j (5,1)) by rw [c0]]
  apply cat _ (rep (own _) _)
  apply cat (same (by decide : 0≤2) (heads ok (i:=0) (by decide) 0) hf (header ok (i:=0) (by decide) (by decide) j))
  apply cat (same (by decide : 1≤2) (heads ok (i:=1) (by decide) 1) hg (header ok (i:=1) (by decide) (by decide) j))
  rw [hr,List.replicate_add,←List.append_assoc]
  apply cat _ (rep (own _) _)
  apply bandLE own uz (fun _ => padded p j) (capped (by decide : 2≤2) (by decide : 1≤4) p j)
    (by rw [List.length_append];exact Nat.add_le_add (heads ok (i:=2) (by decide) 2) (heads ok (i:=3) (by decide) 2)) hz
  intro x hx
  exact (List.mem_append.mp hx).elim (header ok (i:=2) (by decide) (by decide) j x)
    (header ok (i:=3) (by decide) (by decide) j x)

theorem Cert.fineBill (H : Cert p b) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (fine n w p) (denominator n)) := by
  rw [Census.sharedBill p H.lo k n]
  apply groupedPrices
  intro m a c s t ok
  rw [←rawEq ok]
  refine (boundCount ..).trans ?_
  unfold bill flagged fine denominator
  rw [le_div_iff₀ (by positivity),mul_comm,Finset.mul_sum,Nat.cast_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h := Census.chargeLe 2048 (2^72) 0 p (period p) j (Census.grouped b.val true) (raw s t)
  rw [rawLen ok] at h
  exact h.trans (Nat.cast_le.mpr (ticksLE _ (H.shapeLE hj ok) j 0 0))
#print axioms Cert.fineBill
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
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


def width (p : Fin 44) := (Bundle (2^72) p 1).log2 + 1 + 13*28
def charge (t : Tick) := t.idle+t.fresh+t.joins+t.select

theorem pooledBound (p : Fin 44) (a : Group) : charge (pooled p a)≤2^13 := by
  have hd : 2048/2^(lag p) ≤ 2048 := Nat.div_le_self _ _
  have hn := Nat.zero_le (8/2^(lag p))
  have hp := Nat.zero_le (2048/2^(lag p))
  unfold charge pooled
  dsimp only
  split_ifs <;> dsimp only <;> omega

theorem radixCap (z : ℕ) (L : List Tick) (ok : ∀ t∈L,charge t ≤ 2^13) :
    L.foldr (Census.Packed.advance 28 1) z < 2^(z.log2+1+13*L.length) := by
  induction L with
  | nil =>
    simp only [List.foldr_nil,List.length_nil,mul_zero,add_zero]
    exact Nat.lt_log2_self
  | cons t L ih =>
    have e := ih (fun x h => ok x (by simp [h]))
    have le := ok t (by simp)
    rw [List.foldr_cons,List.length_cons, Nat.mul_succ,←Nat.add_assoc,pow_add (_:ℕ) _ 13,mul_comm _ (2^13)]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left e (by decide : 0 < 2^13))
    simp only [Census.Packed.advance,one_pow,mul_one,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ le

theorem carry (p : Fin 44) (L : List Group) (h : L.length≤28) :
    (L.map (pooled p)).foldr (Census.Packed.advance 28 1) (Bundle (2^72) p 1) < 2^(width p) := by
  refine lt_of_lt_of_le (radixCap _ _ ?_) ?_
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact pooledBound p a
  · unfold width
    rw [List.length_map]
    apply Nat.pow_le_pow_right (by decide)
    omega

def packed (n r : ℕ) (p : Fin 44) : TailTable := fun _ a c =>
  Census.Packed.quick 28 28 (width p) (Code (pooled p) n c (coarseCount n r a c))
    (Bundle (2^72) p (2^(width p)))

theorem Cert.packedBill (H : Cert p b) (hi : n≤28) {r : ℕ} (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (packed n r p) (denominator n)) := by
  have cap (c R : ℕ) (hc : c+R≤n) :
      (Code (pooled p) n c R).foldr (Census.Packed.advance 28 1) (Bundle (2^72) p 1)<2^(width p) :=
    carry p (stripe n c R) (by rw [stripeLength hc]; exact hi)
  apply stableExit H.lo hi (by decide : 0<2^72) H.degree H.top hw cap
  intro m a c hc R
  simp only [bill,flagged,denominator,packed,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact le_rfl
#print axioms Cert.packedBill
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
