import Uniform2752LargeFirstReadLineup
import Uniform2752RetainedPrefixWitness

/-! Translate the read intervals of a history into fixed visits.
Only the helper label depends on the realized row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
open Finset Contacts Retained Retained.Prefix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {p w : Path} {s i a d : ℕ}

def runDir (w : Path) (s d t : ℕ) :=
  if t-s = d then !(w.dir t) else w.dir t

def incomingDir (w : Path) (s i d t : ℕ) :=
  if t = s+i then !(w.dir t) else runDir w s d t

def entryInterval (w : Path) (s d : ℕ) : Interval :=
  ⟨s,(w.site s).val,s+min 4 (d+1),(releaseSite w s d).val,true⟩

def incomingInterval (w : Path) (s i d : ℕ) (fixed : Bool) : Interval :=
  ⟨s+i,arrivalSite w (s+i),s+min 4 (d+1),(releaseSite w s d).val,fixed⟩

theorem Reading.run_dir (r : Reading p w s a d)
    (t : ℕ) (lo : s+a ≤ t) (hi : t < s+min 4 (d+1)) :
    p.dir t = runDir w s d t := by
  let j : Fin 4 := ⟨t-s,by omega⟩
  have mem : j ∈ readSet a d := mem_filter.mpr ⟨mem_univ _,by dsimp [j]; omega,by dsimp [j]; omega⟩
  have h := (cut_iff _ _ r.bits.1 r.bits.2.1).mp r.bits j mem
  simpa only [runDir,patternAt,window,j,Nat.add_sub_of_le (show s ≤ t by omega)] using h

theorem Reading.witness (r : Reading p w s 0 d) :
    (entryInterval w s d).witness p (runDir w s d) :=
  ⟨congrArg Fin.val r.start,congrArg Fin.val r.release,r.run_dir⟩

theorem Incoming.witness (r : Incoming p w s i d) (fixed : Bool) :
    (incomingInterval w s i d fixed).witness p (incomingDir w s i d) := by
  refine ⟨r.start.1,congrArg Fin.val r.run.release,?_⟩
  intro t lo hi
  change s+i ≤ t at lo
  unfold incomingDir
  split
  next e => subst t; exact r.start.2
  next ne => exact r.run.run_dir t (by omega) hi

#print axioms Reading.witness
#print axioms Incoming.witness
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Rank
