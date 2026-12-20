import Uniform2754IncompleteRowsSound
import Uniform2754IncompleteShort
import Uniform2754HighSourcePartition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch Cover Uniform2754.HighSource
open _root_.Uniform2754.IncompleteRows
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

namespace Assembly
variable {q : ℕ} {j : Fin 44} {k : Fin 3}

def runAt (j : Fin 44) (k : Fin 3) (L : ℕ) (w : FrameOf) (z : Bucket q × Ticket) :=
  let f := firstFrame k z.2 j.val
  let p := Event.tapes k z.1
  gapAt j.val k q z.1 z.2 ∧
    ∃ y xs ys, Split f p (j.val+1) y L xs ys ∧ xs.length+ys.length ≤ q+2 ∧
      w.reverse = f.reverse ∧ f.atSite 11 w.site y ∧
      Many.roots w p (j.val+1+11) (46-(j.val+1+11)) L

def bySize (j : Fin 44) (k : Fin 3) (L c : ℕ) (z : Bucket q × Ticket) :=
  let t := j.val+1
  let h := Secondary.height t L
  let d : ℤ := gapLimit q (t+11+h)
  let N : ℤ := L*size h
  ∃ w, runAt j k L w z ∧ ∃ xs,
    ((Many.fields w (Event.tapes k z.1) (t+11) h L).clip (N-d)).Trail d (N-d) (-1) 0 xs ∧
    Function.Injective (fun i : Fin xs.length => (xs.get i).key) ∧ 2 ≤ xs.length ∧ xs.length = c

theorem cover (hj : inRange j) (lo : 4 ≤ q) (hi : q ≤ 28)
    (z : Bucket q × Ticket) (e : gapAt j.val k q z.1 z.2) :
    ∃ s ∈ range (gapLimit q (j.val+1+11)), ∃ w, runAt j k (s+1) w z := by
  unfold inRange at hj
  obtain ⟨y,g,xs,ys,sp,len⟩ := gapShape e
  obtain ⟨w,rev,atY,roots⟩ := Many.fromGap _ _ _ _ sp
  rw [show 46-(j.val+1)-11=46-(j.val+1+11) by omega] at roots
  have lim := rootLimit (by omega : 3 ≤ q) hi (by omega : 12 ≤ j.val+1+11) (by omega) roots
  have pos := sp.pos
  refine ⟨g.toNat-1,mem_range.mpr (by omega),w,?_⟩
  unfold runAt
  dsimp only
  rw [show ((g.toNat-1+1:ℕ):ℤ)=g by omega]
  exact ⟨e,y,xs,ys,sp,len,rev,atY,roots⟩

def forestBill (A : Row (j.val+1)) (q L c : ℕ) : ℚ≥0 :=
  (A.primary L c).mass A.moment q c * ((A.forest L c).map (A.dot q)).sum

structure Bills (A : Row (j.val+1)) (k : Fin 3) (q L : ℕ) : Prop where
  explicit : A.explicitForest L = true → ∀ c, 2 ≤ c → c ≤ q →
    probability (bySize (q:=q) j k L c) ≤ 2 * (forestBill (j:=j) A q L c : ℚ)
  area : A.explicitForest L = false →
    probability (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z) ≤
      2 * ((premium A.moment q 0 (A.tiltPrice L) * A.area L * A.dot q (A.tilt L) : ℚ≥0) : ℚ)

theorem atRun (hj : inRange j) (lo : 4 ≤ q) (hi : q ≤ 28)
    {A : Row (j.val+1)} {L : ℕ} (pos : 0 < L) (paid : Bills (j:=j) A k q L) :
    probability (fun z : Bucket q × Ticket => ∃ w, runAt j k L w z) ≤ 2 * (A.atLength q L : ℚ) := by
  rw [Row.atLength]
  split
  · rename_i use
    change _ ≤ 2 * ((∑ c ∈ range (q+1), forestBill (j:=j) A q L c : ℚ≥0) : ℚ)
    push_cast
    rw [mul_sum]
    refine bucketUnion _ _ (bySize j k L) _ ?_ ?_
    · rintro z ⟨w,r⟩
      obtain ⟨_,_,_,_,_,_,_,roots⟩ := r.2
      unfold inRange at hj
      obtain ⟨xs,tr,inj,two⟩ := Secondary.shortList lo hi (by omega : 1 ≤ j.val+1)
        (by omega) roots pos (A.short L use)
      have len := Fintype.card_le_of_injective _ inj
      simp only [Fintype.card_fin] at len
      exact ⟨xs.length,mem_range.mpr (by omega),w,r,xs,tr,inj,two,rfl⟩
    intro c hc
    by_cases h : 2 ≤ c
    · exact paid.explicit use c h (Nat.le_of_lt_succ (mem_range.mp hc))
    have no (z : Bucket q × Ticket) : ¬ bySize j k L c z := by
      rintro ⟨_,_,xs,_,_,a,b⟩; omega
    simp only [probability,Masks.ind,if_neg (no _),avgConst]
    positivity
  exact paid.area (by simp_all)

def Paid (D : GapData) : Prop :=
  ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
    ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)), Bills (j:=j) (D j k i) k (i.val+1) (s+1)

theorem sound {D : GapData} (paid : Paid D) : IncompleteRowsSound D := by
  intro j hj k i lo
  rw [occurrenceCost,avgTimes,incompleteQuote]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  let E := fun z : Bucket (i.val+1) × Ticket => gapAt j.val k (i.val+1) z.1 z.2
  rw [← avgProd (fun z : Bucket (i.val+1) × Ticket => Masks.ind (E z))]
  push_cast
  rw [mul_sum]
  exact bucketUnion E _ (fun s z => ∃ w, runAt j k (s+1) w z) _
    (cover hj lo (by omega)) (fun s hs => atRun hj lo (by omega) (by omega) (paid j hj k i lo s hs))

theorem budget {D : GapData} (paid : Paid D) {limit : ℚ}
    (total : totalCost (incompleteQuote D) ≤ limit) :
    totalCost gapRows ≤ limit :=
  incomplete_budget (sound paid) total

#print axioms budget
end Assembly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
