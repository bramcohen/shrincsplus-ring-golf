import Uniform2754ChainOrderedProofNativeFactors36
import Uniform2754ChainOrderedProofNativeFactors40
import Uniform2754ChainOrderedProofNativeChart41
import Uniform2754ChainOrderedProofNativeChart44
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
#print axioms firstCell
#print axioms middleCell
#print axioms Cert.cachedFine
#print axioms Cert.cachedPool
end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
