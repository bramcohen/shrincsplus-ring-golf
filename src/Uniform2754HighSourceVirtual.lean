import Uniform2754HighSourceSplice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x : Ticket) (i : ℕ)

theorem startOne :
    (firstFrame k x i).atSite 0 ((Event.path k x).site (i+1)) 1 := by
  rw [Path.follows]
  unfold firstFrame FrameOf.atSite orient Sibling Geometry.same
  cases a : (Event.path k x).dir i <;> simp [step,size] <;> omega

def virtual : ℕ → Site
  | 0 => (Event.path k x).site (i+1)
  | j+1 => step (virtual j) ((firstFrame k x i).turnBit false)

theorem virtualSite (j : ℕ) :
    (firstFrame k x i).atSite j (virtual k x i j) (size j) := by
  induction j with
  | zero => exact startOne k x i
  | succ j ih =>
    rw [virtual,size_succ]
    simpa only [Bool.toNat_false,Nat.cast_zero,add_zero] using
      (firstFrame k x i).stepSite ih false

theorem targetBand (j : ℕ) :
    ∃ z, size j ≤ z ∧ z < 2*size j ∧
    (firstFrame k x i).atSite j ((Event.path k x).site (i+1+j)) z := by
  induction j with
  | zero => exact ⟨1,by decide,by decide,startOne k x i⟩
  | succ j ih =>
    obtain ⟨z,l,r,e⟩ := ih
    let f := firstFrame k x i
    let d := (Event.path k x).dir (i+1+j)
    let c := f.turnBit d
    have a : f.turnBit c=d := by
      unfold c FrameOf.turnBit
      cases f.reverse <;> simp
    have b := bitNat c
    unfold Geometry.bit at b
    rw [size_succ,←Nat.add_assoc,Path.follows]
    refine ⟨2*z+c.toNat,by omega,by omega,?_⟩
    have g := f.stepSite e c
    rw [a] at g
    exact g

theorem apartSite (j : ℕ) (hj : j≤9) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    u≠(Event.path k x).site (i+1+j) := by
  intro e
  obtain ⟨z,l,r,p⟩ := targetBand k x i j
  rw [←e] at p
  have h : size j ≤ 512 := size_mono hj
  have g := size_pos j
  unfold FrameOf.atSite Geometry.same at p hit
  omega

theorem sharedSite (j : ℕ) {u : Site}
    (hit : (firstFrame k x i).atSite j u (1024+size j)) :
    step u ((firstFrame k x i).turnBit true) = virtual k x i (j+1) :=
  meetEdge hit (virtualSite k x i j)
#print axioms apartSite
#print axioms sharedSite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
