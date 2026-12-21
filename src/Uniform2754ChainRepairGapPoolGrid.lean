import Uniform2754ChainRepairGapTrailSchedule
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


namespace Forest.Walk
def gridBase (g : ℤ) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) :=
  Extra.base o (Grouped.supplement ⟨a,g,0,[]⟩ D x V) (slotsHere g a)
def gridFee (e g : ℤ) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) (y : ℤ) (t : Tile) :=
  (GapEdges.aliasFee t + o * GapEdges.edge t) *
    Extra.bonus o (Grouped.supplement ⟨a,g,0,[]⟩ D x V) (SheetMass.slotRate (y+e))
      (slotsHere g a) t

def Grid (i : Fin 63) (e g : ℤ) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) (r : ℚ) :=
  0 ≤ gridBase g a D o x V ∧
  ∃ P : ℤ → ℚ,(∑ y ∈ starts i,P y) ≤ r ∧
    ∀ y ∈ starts i,∃ (S T : Finset Tile) (A B : ℤ → ℤ → ℚ),
      Admits (front y) S i.val y (gridFee e g a D o x V y) A ∧
      Admits (back y (i.val+1)) T (i.val+1) (2048-y-(i.val+1)) (gridFee e g a D o x V y) B ∧
      gridBase g a D o x V * A (-1) 0 * B (-1) 0 ≤ P y

variable {i : Fin 63} {j : ℕ}
theorem routed (hj : j<26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    {q : ℚ} {m : ℕ} {v : ℕ → ℕ} {u D o : ℚ} {Z : Scale} {W : ℕ → ℚ}
    (cert : Plan.Projected n B v) (cut : j+12 ≤ B)
    (route : Route n (j+1) m u) (start : j+1 ≤ m) (stop : m ≤ B)
    (hd : 1 ≤ D) (ho : 0 ≤ o) (zero : ∀ h,Z.V h 0=0)
    (rows : ∀ h ≤ n,h≠1 → ∃ (x r : ℚ),0 ≤ x ∧ 0 < x^h ∧
      Grid i w.offset w.width w.depth D o x (Grouped.read Z h) r ∧ r/x^h ≤ W h)
    (bill : Grouped.linear (Coins.Integers.census v) (j+12) B m u n W ≤
      D^(need n (j+12) w.depth w.width)*q) :
    RoutedTicket n k hj w hw (fun d => o^d) q := by
  refine .inr ⟨B,m,v,u,D,o,1,Z,W,cert,cut,route,start,stop,hd,ho,zero_le_one,zero,?_,?_,bill⟩
  · intro h _;simp
  intro h t s
  obtain ⟨x,r,hx,nz,⟨nb,P,f,e⟩,z⟩ := rows h t s
  exact ticket (emptyRoster n k hj w hw) P nb e zero_le_one h hx nz (by
    rw [one_mul]; exact (div_le_div_of_nonneg_right f nz.le).trans z)
theorem directGrid (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    {p D o r q : ℚ} (pos : 0 < j) (route : Route n (j+1) 44 p)
    (hd : 1 ≤ D) (ho : 0 ≤ o) (Z : Scale)
    (grid : Grid i w.offset w.width w.depth D o 0 (Grouped.read Z 0) r)
    (bill : p*r ≤ D^(need n (j+12) w.depth w.width)*q) :
    RoutedTicket n k hj w hw (fun d => o^d) q := by
  obtain ⟨nb,P,f,e⟩ := grid
  obtain ⟨T,ex,le⟩ := fold (emptyRoster n k hj w hw) P nb e
  refine .inl ⟨pos,p,D,o,1,Z,T,route,hd,ho,zero_le_one,fun _ _ => by simp,ex,?_⟩
  apply le_trans _ bill
  apply mul_le_mul_of_nonneg_left _ (pathNN route)
  rw [one_mul]
  exact le.trans f

#print axioms directGrid
#print axioms routed
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

