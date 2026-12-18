import Uniform2754ChainOrderedProofCone
import Uniform2754ChainOrderedProofPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {a w : Contacts.Path} {f : FrameOf} {t g n i : ℕ}

theorem beforeTurn (base : f.atSite 0 (w.site t) 1)
    (dir : f.turnBit (w.dir (t+i))=false) :
    away f i i (Sibling w (t+i)) := by
  obtain ⟨x,l,r,s⟩ := cone base i
  have q := f.stepSite s (f.turnBit (!(w.dir (t+i))))
  rw [unturn] at q
  have b : f.turnBit (!(w.dir (t+i))) = true := by
    cases h : f.reverse <;> cases z : w.dir (t+i) <;> simp [FrameOf.turnBit,h,z] at dir ⊢
  rw [b] at q
  refine ⟨2*x+1,?_,?_,?_⟩
  · rw [Nat.sub_self,pow_zero,pow_succ];omega
  · rw [pow_succ _ (i+1)]; omega
  push_cast;simpa [Sibling] using q

inductive Below : Site → ℕ → Site → Prop where
  | root (x : Site) : Below x 0 x
  | more {x y : Site} {l : ℕ} (h : Below x l y) (b : Bool) : Below x (l+1) (move y b)

theorem retain {p z : Site} {l : ℕ} (h : Below p l z) (v : away f n i p) (hn : n ≤ i) :
    away f n (i+l) z := by
  induction h with
  | root => exact v
  | more _ b ih => exact away.descend ih (hn.trans (Nat.le_add_right ..)) b

theorem retiredTree (base : f.atSite 0 (w.site t) 1)
    (first : ∀ b ≤ n, f.turnBit (w.dir (t+b))=true ↔ b=n)
    (a0 : f.atSite g (a.site (t+g)) (↑(1024+2^g:ℕ))) (u : g ≤ 8) (ng : n < g)
    (ne : i ≠ n) {l : ℕ} (h : i+l < 10) {z : Site} (d : Below (Sibling w (t+i)) l z) :
    ¬ Pair (a.site (t+(i+l))) z := by
  have e : ∃ q ≤ i, q < g ∧ away f q i (Sibling w (t+i)) := by
    by_cases c : n < i
    · exact ⟨n,c.le,ng,deferred base ((first n le_rfl).mpr rfl) c⟩
    have b := mt (first i (by omega)).mp ne
    exact ⟨i,le_rfl,by omega,beforeTurn base (by simpa using b)⟩
  obtain ⟨q,qi,qg,v⟩ := e
  have hh := retain d v qi
  rintro (e|e)
  · exact hh.notChild a0 u h qg (bitX:=false) e.symm
  exact hh.notChild a0 u h qg (bitX:=true) e.symm
#print axioms retiredTree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
