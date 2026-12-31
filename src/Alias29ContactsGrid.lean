import Alias29ContactsGridBuild
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
abbrev Label := Fin 3 × Fin 28
abbrev AtLabel (l : Label) := Build l.1 (l.2.val+1)
abbrev Whole := (l : Label) → AtLabel l
instance inputNonempty (l : Label) : Nonempty (AtLabel l) :=
  ⟨(fun _ => (⟨0,(Event.limits _).1⟩,fun _ => false),
    fun i _ => ⟨0,(Paths.limits _).1⟩,fun _ => ⟨0,by positivity⟩)⟩
def flatLaw (A : Type) [Fintype A] [Nonempty A] : Law A where
  wt _ := 1/(Fintype.card A:ℚ)
  pos _ := by positivity
  unit := by
    have a : 0 < (Fintype.card A:ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self a.ne']
theorem flatMean {A : Type} [Fintype A] [Nonempty A] (f : A → ℚ) : (flatLaw A).ev f = avg f := by
  rw [Law.ev,avg,sum_div]
  exact sum_congr rfl fun _ _ => by rw [flatLaw];dsimp only;ring

def actualGrid : Load.Grid Whole where
  dist _ _ := flatLaw Whole
  cell k j b := physical k (Nat.succ_pos j.val) (b (k,j))

theorem cellMean (k : Fin 3) (i : Fin 28) (f : Block → ℚ) :
    (actualGrid.dist k i).ev (fun b => f (actualGrid.cell k i b)) =
      avg (fun b => f (physical k (Nat.succ_pos i.val) b)) := by
  change (flatLaw Whole).ev _ = _
  rw [flatMean]
  exact FitsCert.one AtLabel (k,i) (fun b => f (physical k (Nat.succ_pos i.val) b))

def low (k : Fin 3) (n : ℕ) (a : Bucket n) :=
  if 0 < n ∧ n ≤ 28 then External.regular k n a else 0
theorem lowPos (k : Fin 3) (n : ℕ) (a : Bucket n) : 0 ≤ low k n a := by
  unfold low
  split
  · exact allPos k a
  exact le_rfl
def actualLaw : Load.TableLaw actualGrid where
  score := low
  matchesTest := by
    intro f h0 _ k n
    unfold Load.Grid.test
    by_cases h : 0 < n ∧ n ≤ 28
    · cases n with
      | zero => omega
      | succ m =>
        rw [dif_pos h,cellMean k _ (fun b => b.value f)]
        simp only [low,h,if_true,Nat.add_sub_cancel]
        exact (integratedValue k (Nat.succ_pos m) f).symm
    simp only [dif_neg h,low,if_neg h,h0,ShrincsGolfCandidate.CodeW.umean,sum_const_zero,zero_div]

#print axioms actualLaw
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
