import Uniform2754ChainRepairGapLoadMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
open Paired.Forest
variable {j : ℕ} {i : Fin 63} 

def RowPaid (k : Fin 3) (n j : ℕ) (i : Fin 63) (q : ℚ) :=
  (j=0 ∧ ∃ (w : WindowPlan 0 i) (hw : w.depth ≤ 11),
    Menu n k (by decide : 0 < 26) w hw 1 (rootM k n) q) ∨
  ∃ (b : Fin 11) (c : ℕ), j=4*b.val+c ∧ c<4 ∧
    ∃ (hj : 4*b.val+c<26) (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
      (V : Tier → ℚ) (Q : ℕ → Paired.Scalar),
      (∀ s,0 ≤ V s) ∧
      (∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
        (forecast n k (4*b.val+c) s) (V s)) ∧
      (Single.PackedCheck n (Event.width k) b c (fun g r => V (grouping n c g r)) Q ∨
        Single.WordCheck (n:=n) (Event.width k) b c
          (fun g r => V (grouping n c (Single.summary b.val g) r)) Q) ∧
      Paired.starting (Event.width k) n false (Q 0) ≤ q

theorem RowPaid.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} (test : RowPaid k n j i q) :
    occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * q := by
  rcases test with ⟨rfl,w,hw,h⟩|⟨b,c,rfl,hc,hj,w,hw,V,Q,nn,e,v,x⟩
  · exact rootMenu lo hi w hw h
  rcases v with v|v
  · exact (viaMenu lo hi hj hc w hw V nn e Q v).trans (mul_le_mul_of_nonneg_left x (Load.capPos k))
  exact (viaWordMenu lo hi hj hc w hw V nn e Q v).trans (mul_le_mul_of_nonneg_left x (Load.capPos k))

def omitted (n j : ℕ) (i : Fin 63) :=
  ¬ ((i.val+1:ℤ) ≤ gapLimit n (j+12) ∧
      (i.val+1:ℤ).toNat ≤ Wave.window n (firstU n) (46-(j+12)) (i.val+1:ℤ).toNat)

theorem absent {k : Fin 3} (h : omitted n j i) :
    occurrenceCost (lengthEvent j i) k n = 0 := by
  have no (b : Bucket n) (x : Ticket) : ¬lengthEvent j i k n b x :=
    fun e => h ⟨e.2.1,e.2.2.1⟩
  simp [occurrenceCost,Masks.ind,no,avgConst]

def lengthLine (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ y : Fin 63 → ℚ,(∀ i,RowPaid k n j i (y i) ∨ (omitted n j i ∧ 0 ≤ y i)) ∧
    commonPrice k n * (Load.unitCap k * ∑ i,y i) ≤ q

theorem lengthLine.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} (h : lengthLine k n j q) :
    commonPrice k n * (∑ i,occurrenceCost (lengthEvent j i) k n) ≤ q := by
  obtain ⟨y,r,t⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) t
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases r i with a|⟨e,v⟩
  · exact a.bound lo hi
  rw [absent e]
  exact mul_nonneg (Load.capPos _) v
#print axioms lengthLine.bound
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

