import Uniform2754ChainOrderedProofNativeFactors36
import Uniform2754ChainOrderedProofNativeFactors40
import Uniform2752NativeChart41Fast
import Uniform2754ChainOrderedProofNativeChart44
import Uniform2754ChainOrderedProofNativeHorner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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
def earlySlot (v : ℕ×ℕ) (d q : ℕ) :=
  (d.factorial:ℚ) * (((v.2 / v.1^q) % v.1:ℕ):ℚ) / (2*1024^q)
def earlyTable (p : Fin 44) (P : ℕ → ℕ×ℕ) : Matrix := fun d a r =>
  ⌈(2:ℚ)^72 * (∑ q∈range (d+1),earlySlot (P d) d q * fastBase p a r q)⌉₊

def middleTable (P : ℕ → ℚ×ℚ) : Matrix := fun d a r =>
  ⌈(2:ℚ)^72 * ((P d).1 * final4 a r + (P d).2 * final4 (a+1) r)⌉₊

theorem earlyOk (p : Fin 44) (h : p.val<36) (P : ℕ → ℕ×ℕ)
    (v : ∀ d∈degrees p,Census.Moments.coded p d 1+1=(P d).1 ∧
       Census.Moments.coded p d (P d).1=(P d).2) :
    Audited p (earlyTable p P) := by
  intro d hd a r u
  rw [←scheduledOk p d hd a r u]
  have x := v d hd
  simp only [earlyTable,earlySlot,scheduled,compact,if_pos h,feeSlots,x.1,x.2]

theorem middleOk (p : Fin 44) (l : 36≤p.val) (h : p.val<40) (P : ℕ → ℚ×ℚ)
    (v : ∀ d∈degrees p,Census.Moments.low p d=(P d).1 ∧ Census.Moments.high p d=(P d).2) :
    Audited p (middleTable P) := by
  intro d hd a r u
  rw [←scheduledOk p d hd a r u]
  have x := v d hd
  simp only [middleTable,scheduled,compact,if_neg (show ¬p.val<36 by omega),if_pos h,x.1,x.2]

theorem table33 : Audited 32 (earlyTable 32 pair33) := by
  apply earlyOk 32 (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid33 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table34 : Audited 33 (earlyTable 33 pair34) := by
  apply earlyOk 33 (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid34 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table35 : Audited 34 (earlyTable 34 pair35) := by
  apply earlyOk 34 (by decide)
  intro d hd
  have q : d ∈ Icc 3 9 := hd
  exact valid35 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table36 : Audited 35 (earlyTable 35 pair36) := by
  apply earlyOk 35 (by decide)
  intro d hd
  have q : d ∈ Icc 3 8 := hd
  exact valid36 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table37 : Audited 36 (middleTable pair37) := by
  apply middleOk 36 (by decide) (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid37 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table38 : Audited 37 (middleTable pair38) := by
  apply middleOk 37 (by decide) (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid38 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table39 : Audited 38 (middleTable pair39) := by
  apply middleOk 38 (by decide) (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid39 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

theorem table40 : Audited 39 (middleTable pair40) := by
  apply middleOk 39 (by decide) (by decide)
  intro d hd
  have q : d ∈ Icc 3 10 := hd
  exact valid40 d (mem_Icc.mp q).1 (mem_Icc.mp q).2

def cached (p : Fin 44) : Matrix :=
  match p.val with
  | 32 => earlyTable 32 pair33
  | 33 => earlyTable 33 pair34
  | 34 => earlyTable 34 pair35
  | 35 => earlyTable 35 pair36
  | 36 => middleTable pair37
  | 37 => middleTable pair38
  | 38 => middleTable pair39
  | 39 => middleTable pair40
  | 40 => chart41
  | 41 => chart42
  | 42 => chart43
  | 43 => chart44
  | _ => scheduled p

theorem cachedOk (p : Fin 44) (lo : 32≤p.val) : Audited p (cached p) := by
  have top := p.isLt
  have cases : p.val=32 ∨ p.val=33 ∨ p.val=34 ∨ p.val=35 ∨ p.val=36 ∨ p.val=37 ∨ p.val=38 ∨ p.val=39 ∨ p.val=40 ∨ p.val=41 ∨ p.val=42 ∨ p.val=43 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h
  · rw [show p = 32 from Fin.ext h];exact table33
  · rw [show p = 33 from Fin.ext h];exact table34
  · rw [show p = 34 from Fin.ext h];exact table35
  · rw [show p = 35 from Fin.ext h];exact table36
  · rw [show p = 36 from Fin.ext h];exact table37
  · rw [show p = 37 from Fin.ext h];exact table38
  · rw [show p = 38 from Fin.ext h];exact table39
  · rw [show p = 39 from Fin.ext h];exact table40
  · rw [show p = 40 from Fin.ext h];exact audit41
  · rw [show p = 41 from Fin.ext h];exact audit42
  · rw [show p = 42 from Fin.ext h];exact audit43
  · rw [show p = 43 from Fin.ext h];exact audit44

theorem Cert.cachedFine (H : Cert p b) (hi : n≤28) (w : Window) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (batch (cached p) p n w) (denominator n)) :=
  H.matrixBill (cachedOk p H.lo) hi w
theorem Cert.cachedPool (H : Cert p b) (hi : n≤28) {r : ℕ} (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (job p (cached p) n r) (denominator n)) :=
  H.jobBill (cachedOk p H.lo) hi hw
set_option maxHeartbeats 16000000 in
theorem firstCell : Census.Packed.price (2^72) 32 3 0 0 = 0x20bc1d9e68a6 := by
  rw [←table33 3 (by decide) 0 0 (by decide)]
  decide +kernel
set_option maxHeartbeats 16000000 in
theorem middleCell : Census.Packed.price (2^72) 36 3 0 0 = 0x1c00449d2fe9d5 := by
  rw [←table37 3 (by decide) 0 0 (by decide)]
  decide +kernel
end Invoice
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {p : Fin 44} {b : Fin 11}
open Census.Packed
namespace Invoice
open Census (Group Tick)

theorem detailBound (p : Fin 44) (m a v : ℕ) (hv : v≤4) :
    charge (detailed p m (a,v)) ≤ 2^13 := by
  have hp : 2^(3-lag p) ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show 3-lag p≤3 by omega)
  unfold detailed
  dsimp only
  split_ifs <;> first | exact pooledBound _ _ | unfold charge; dsimp only; omega

theorem shapeBound (p : Fin 44) (m n : ℕ) (w : Window) (o : Bool) (a c : ℕ) :
    ∀ t∈shape (detailed p m) n w o a c, charge t≤2^13 := by
  intro t h
  simp only [shape,strip,List.mem_append,List.mem_replicate] at h
  rcases h with (((⟨_,rfl⟩|⟨_,rfl⟩)|((⟨_,rfl⟩|⟨_,rfl⟩)|((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)))|⟨_,rfl⟩) <;>
    exact detailBound _ _ _ _ (by decide)

structure Panel where
  bits : ℕ
  data : ℕ

def panel (M : Finset ℕ) (T : Matrix) : Panel :=
  let W := (Census.Packed.assemble 28 M T 1).log2 + 1 + 13*28
  ⟨W,Census.Packed.assemble 28 M T (2^W)⟩

def Panel.run (A : Panel) (L : List Tick) := quick 28 28 A.bits L A.data

theorem panelEq (M : Finset ℕ) (T : Matrix) (L : List Tick)
    (hm : ∀ j∈M,j≤28) (len : L.length≤28) (ok : ∀ t∈L,charge t≤2^13) :
    (panel M T).run L = accelerated M T L := by
  rw [acceleratedEq M T L hm]
  simp only [Panel.run,panel,Census.Packed.assembleEq]
  apply fusedQuick T L hm len
  refine lt_of_lt_of_le (radixCap _ _ ok) ?_
  apply Nat.pow_le_pow_right (by decide)
  omega

def shared (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, (panel ((degrees p).filter (fun j => bucket p j=i)) (cached p)).run
    (shape (detailed p (peak p i)) n w o a c)

def common (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  (panel (degrees p) (cached p)).run (Code (pooled p) n c (coarseCount n r a c))

theorem sharedEq (H : Cert p b) (n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤28) : shared p n w o a c=fine n w p o a c := by
  rw [←H.fastEq,←batchEq H (cachedOk p H.lo) n w o a c h hi]
  refine sum_congr rfl fun i _ => panelEq _ _ _ ?_ ?_ (shapeBound _ _ _ _ _ _ _)
  · intro j hj
    apply H.degree
    rw [degreeEq]
    exact (mem_filter.mp hj).1
  · rw [shapeLen _ _ _ _ _ _ h];exact hi

theorem commonEq (H : Cert p b) (n r : ℕ) : common p n r=packed n r p := by
  rw [←jobEq H (cachedOk p H.lo)]
  funext o a c
  simp only [common,Panel.run,panel,Census.Packed.assembleEq,job]
end Invoice
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {p : Fin 44} {b : Fin 11}
open Census.Packed
namespace Invoice
open Census (Group Tick)


theorem tickZero (T : ℕ → ℕ → ℕ) (L : List Tick) (m a r : ℕ)
    (h : L.length < m) : Census.tickRun T L m a r=0 := by
  induction L generalizing m a r with
  | nil => simp [Census.tickRun,show m≠0 by omega]
  | cons t L ih =>
    rw [List.length_cons] at h
    change Census.tickStep t (Census.tickRun T L) m a r = _
    simp only [Census.tickStep,ih m a r (by omega),ih m a (r+1) (by omega),
      ih m (a+1) r (by omega),ih (m-1) a r (by omega),mul_zero,add_zero,ite_self]

def blockPanel (N : ℕ) (M : Finset ℕ) (T : Matrix) : Panel :=
  let S := M.filter (fun m => m≤N)
  let W := (Census.Packed.assemble N S T 1).log2 + 1 + 13*N
  ⟨W,Census.Packed.assemble N S T (2^W)⟩

def readAt (N : ℕ) (A : Panel) (L : List Tick) := quick N N A.bits L A.data

theorem readAtEq (N : ℕ) (M : Finset ℕ) (T : Matrix) (L : List Tick)
    (hm : ∀ j∈M,j≤28) (len : L.length≤N) (top : N≤28) (ok : ∀ t∈L,charge t≤2^13) :
    readAt N (blockPanel N M T) L = (panel M T).run L := by
  rw [panelEq M T L hm (len.trans top) ok,acceleratedEq M T L hm]
  simp only [readAt,blockPanel,Census.Packed.assembleEq]
  have eq : Census.Packed.advance N 1 = Census.Packed.advance 28 1 := by
    funext t z
    simp only [Census.Packed.advance,one_pow]
  rw [fusedQuick]
  · apply sum_subset (filter_subset _ _)
    intro j hj hn
    apply tickZero
    simp only [mem_filter,hj,true_and,not_le] at hn
    omega
  · exact fun j hj => (mem_filter.mp hj).2
  · exact len
  · rw [eq]
    refine lt_of_lt_of_le (radixCap _ _ ok) ?_
    apply Nat.pow_le_pow_right (by decide)
    omega

def narrow (N : ℕ) (p : Fin 44) (n : ℕ) (w : Window) : TailTable := fun o a c =>
  ∑ i : Fin 3, readAt N (blockPanel N ((degrees p).filter (fun j => bucket p j=i)) (cached p))
    (shape (detailed p (peak p i)) n w o a c)

def joined (N : ℕ) (p : Fin 44) (n r : ℕ) : TailTable := fun _ a c =>
  readAt N (blockPanel N (degrees p) (cached p)) (Code (pooled p) n c (coarseCount n r a c))

theorem narrowEq (H : Cert p b) (N n : ℕ) (w : Window) (o : Bool) (a c : ℕ)
    (h : w.x + max a c ≤ n) (hi : n≤N) (top : N≤28) :
    narrow N p n w o a c=fine n w p o a c := by
  rw [←sharedEq H n w o a c h (hi.trans top)]
  refine sum_congr rfl fun i _ => readAtEq N _ _ _ ?_ ?_ top (shapeBound _ _ _ _ _ _ _)
  · intro j hj
    apply H.degree
    rw [degreeEq]
    exact (mem_filter.mp hj).1
  · rw [shapeLen _ _ _ _ _ _ h];exact hi

theorem joinedEq (H : Cert p b) (N n r : ℕ) (o : Bool) (a c : ℕ)
    (h : c≤n) (hi : n≤N) (top : N≤28) : joined N p n r o a c=packed n r p o a c := by
  rw [←commonEq H]
  refine readAtEq N _ _ _ ?hm ?len top ?ok
  case ok =>
    intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact pooledBound p x
  case hm =>
    intro j hj
    apply H.degree
    rw [degreeEq]
    exact hj
  case len =>
    unfold Code
    rw [List.length_map,stripeLength (by unfold coarseCount;omega)]
    exact hi

end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
