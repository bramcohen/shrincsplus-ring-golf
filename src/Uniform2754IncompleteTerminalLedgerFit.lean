import Uniform2754IncompleteTerminalLedgerSets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
namespace Ledger
variable {B : ℕ} {S U T : Finset (Fin n)} {w e : Shape n} {bs : List Bool}
    {c : Ledger n} {p : ℕ → ℚ≥0 × ℚ≥0}

def heads (c : Ledger n) (B : ℕ) (bits : List Bool) :=
  if B = 36 then bothHeads bits c.first.runs c.last.runs else lastHeads 40 bits c.last.runs

def lengths (c : Ledger n) (B : ℕ) :=
  if B = 36 then bothLengths c.first.runs c.last.runs else lastLengths c.last.runs

structure Fits (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S U T : Finset (Fin n)) (w e : Shape n) : Prop where
  sets : c.Partition B S
  repair : c.repairMatch B e
  target : e.1 = bs ++ w.1
  len : e.1.length = 46-B
  outside : ∀ i ∉ S, e.2 i = ⟨0,0,[]⟩
  fresh : ∀ i ∈ c.freshSet B S, e.2 i = reframe B e.1 (w.2 i)
  sub : T ⊆ c.ordinaryLabels B
  two : ∀ i ∈ T, (w.2 i).bits.length = 2
  tails : hasTails (c.ordinaryLabels B) T w (c.heads B e.1) (c.lengths B) e
  price : (∏ i ∈ c.ordinaryLabels B, unitFee p (decide (i ∈ U)) (c.heads B e.1 i)) =
    c.prices p B U

theorem Fits.recover {z : Shape n} (a : c.Fits p B bs S U T w e)
    (b : c.Fits p B bs S U T w z)
    (eq : ∀ i ∈ c.ordinaryLabels B, e.2 i = z.2 i) : e = z := by
  have target := a.target.trans b.target.symm
  refine Prod.ext target ?_
  funext i
  by_cases hi : i ∈ S
  · rw [a.sets.all.1] at hi
    rcases mem_union.mp hi with h|h
    · exact eq i h
    rcases mem_union.mp h with r|f
    · rcases mem_union.mp r with l|l
      · exact (a.repair.1 i l).trans (b.repair.1 i l).symm
      exact (a.repair.2 i l).trans (b.repair.2 i l).symm
    rw [a.fresh i f,b.fresh i f,target]
  exact (a.outside i hi).trans (b.outside i hi).symm

theorem fitsSum (A : Finset (Shape n)) (h : ∀ e ∈ A, c.Fits p B bs S U T w e) :
    ∑ e ∈ A, rowFee p (c.ordinaryLabels B) U e ≤ c.prices p B U * ((1:ℚ)/4)^T.card := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · rw [sum_empty]
    apply mul_nonneg _ (by positivity)
    unfold prices
    apply mul_nonneg _ (wordBitsNN ..)
    split
    · exact wordBitsNN ..
    rw [centerPowers]
    positivity
  have a := h z hz
  rw [←a.price]
  apply guardTails _ _ _ _ _ _ (c.lengths B) A id a.sub a.two
  · intro e he
    rw [←show e.1 = z.1 from (h e he).target.trans a.target.symm]
    exact (h e he).tails
  exact fun e he y hy => (h e he).recover (h y hy)

#print axioms Fits.recover
#print axioms fitsSum
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
