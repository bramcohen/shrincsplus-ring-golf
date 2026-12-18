import SeamMini
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem invert (p : ℕ) (k : p < 2049) (h : 2*p%2049=0 ∨ 2*p%2049=2047 ∨ 2*p%2049=2048) :
    p=0 ∨ p=2048 ∨ p=1024 := by
  by_cases b : 2*p<2049
  · rw [Nat.mod_eq_of_lt b] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show 2*p-2049<2049 by omega)] at h
    omega

theorem normalize (u p a d : ℕ) (k : u < 2049)
    (h : ((u:ℤ)-p)%2049=((1-2*(a:ℤ))*d)%2049) : u=nextAt p a d := by
  have g := congrArg (fun z : ℤ => ((p:ℤ)+z)%2049) h
  simp only [Int.add_emod_emod] at g
  rw [show (p:ℤ)+(u-p)=u by ring, Int.emod_eq_of_lt (by omega) (by omega)] at g
  unfold nextAt
  rw [←g, Int.toNat_natCast]

def parent (v : Path) := (edge v 42).1.val
def first (v : Path) := (edge v 41).2
def second (v : Path) := (edge v 42).2

theorem targets (x : Phys) (h : Trio.exceptional x) :
    parent (liftPath x)=0 ∨ parent (liftPath x)=2048 ∨ parent (liftPath x)=1024 := by
  have c := (pairRead (liftPath x) (r:=13) (d:=0) (by decide) (by decide) (by decide)).1
  have e : pos 16 (draw x) 13 1 = parent (liftPath x) := by
    have t := endOffset
    rw [show 14 = 13+1 by rfl,nextOffset] at t
    change offset 13 + 3 = 44 at t
    rw [show offset 13+0=41 by omega,edgeChild _ 41 (by decide)] at c
    rw [parent,edge]
    exact c
  unfold Trio.exceptional seam at h
  rw [e] at h
  have k : parent (liftPath x)<2049 := (edge (liftPath x) 42).1.isLt
  exact invert _ k h

theorem atEnd (v : Path) : lowPos v=(2*parent v+(second v).val)%2049 := by
  rw [preChild,child,parent,second]

theorem stepSigned (v y : Path) (a : touch (edge v 41) (edge y 41)) :
    ∃ d : Fin 3, parent v = nextAt (parent y) (first y) d := by
  have f : ∃ d : Fin 3, shift (edge v 41) (edge y 41) = (side (edge y 41)*d.val)%2049 := by
    by_cases g : child (edge v 41)=child (edge y 41)
    · exact ⟨0,by simp [shift,g]⟩
    rcases leftShift _ _ a g with w|⟨_,w⟩
    · exact ⟨1,by simpa using w⟩
    · exact ⟨2,by simpa [mul_comm] using w⟩
  obtain ⟨d,h⟩ := f
  have l := (shiftAt v y 41 (by decide)).trans h
  unfold rel side at l
  change ((parent v:ℤ)-parent y)%2049 = ((1-2*((first y).val:ℤ))*d.val)%2049 at l
  exact ⟨d,normalize _ _ _ _ (edge v 42).1.isLt l⟩

def fee (x : Phys) (v : Path) : ℚ :=
  limit (parent (liftPath x)) (first (liftPath x)) (second (liftPath x)) (parent v)/4
theorem shortProjection (v : Path) (x : Phys) (h : Trio.exceptional x)
    (a : touch (edge v 41) (edge (liftPath x) 41)) :
    ((area (parent v*2) 2 (wanted x+2304)).card : ℚ) / 4 ≤ fee x v := by
  obtain ⟨d,r⟩ := stepSigned _ _ a
  rw [fee,r,wanted,atEnd]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (finiteCap _ (targets x h) _ _ d)) (by norm_num)

#print axioms shortProjection
end
end Short2755.Primary.Trio.Track.Price
