import Uniform2754ChainPrefixProofShortBits
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29
theorem sharedBits (hb : 8 ≤ b.val) (c k : ℕ) (p : Bool → ℕ) (R : ℕ) (i flag neg : Bool) :
    bitsSum b c k p R i flag neg = bitsSum 8 c k p R i flag neg := by
  have e : b = 8 ∨ b = 9 ∨ b = 10 := by
    have : b.val=8 ∨ b.val=9 ∨ b.val=10 := by omega
    rcases this with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    exact Or.inr (Or.inr (Fin.ext h))
  have hc : cap b.val = cap 8 := by rcases e with rfl|rfl|rfl <;> rfl
  have hr : radix b.val = radix 8 := by rcases e with rfl|rfl|rfl <;> rfl
  have hl : Paths.lookup b.val = Paths.lookup 8 := by rcases e with rfl|rfl|rfl <;> rfl
  have hp : Paths.packed b.val = Paths.packed 8 := by rw [Paths.packed,hr,hl];rfl
  have hk : PairLite.totalCost b.val = PairLite.totalCost 8 := by
    have a : FastRows.lookup b.val = FastRows.lookup 8 := by rcases e with rfl|rfl|rfl <;> rfl
    have d : FastRows.radix b.val = FastRows.radix 8 := by rcases e with rfl|rfl|rfl <;> rfl
    have f : FastRows.cap b.val = FastRows.cap 8 := by rcases e with rfl|rfl|rfl <;> rfl
    have eq : FastEnd.projectAll b.val = FastEnd.projectAll 8 := by
      unfold FastEnd.projectAll
      rw [d]
      simp only [a,f]
    have fm : FastEnd.fastMass b.val = FastEnd.fastMass 8 := by
      funext x y z w
      simp only [FastEnd.fastMass,FastEnd.projChunk,eq]
    funext G
    exact congrArg (fun (M : ℕ → ℕ → ℕ → ℕ → ℕ) => FastRows.total (fun x => FastRows.total (fun y =>
      FastRows.total (fun z => FastRows.total (fun w =>
        let v := M x y z w
        if v=0 then 0 else (v:ℤ)*G x y z w) 10) 10) 10) 10) fm
  have hm : Paired.markSlot b.val = Paired.markSlot 8 := by
    funext s i; simp only [Paired.markSlot,hc]
  have ht : clipped b c = clipped 8 c := by
    funext s i; simp only [clipped,hc];rfl
  simp only [bitsSum,wordTerm,wholeCost,hk,costAt,hm,manual,asked,perBand,
    shortOff,cutCenter,cutSpan,feeVisitor,feeSender,closeSpan,exitSpan,
    readily,spanCount,Paired.selected,Paths.cnt,Paths.chunk,hp,ht,hc,hr]
  <;> rfl

#print axioms sharedBits
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
