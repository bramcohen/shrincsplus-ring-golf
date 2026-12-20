import Uniform2754IncompleteWaveCatalog
import Uniform2754IncompleteTerminalLate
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
namespace EarlyCut
open Terminal
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s L : Finset (Fin n)} {B : ℕ}

def snapshotRole (k : Fin 3) (B d : ℕ) (r x : Ticket) : Role :=
  let y := (Event.path k x).site (B+d)
  let z := _root_.Short2755.Primary.RootGame.Alias29.Geometry.orient false ((Event.path k r).site B).val y.val d
  ⟨d,z % 2049,readBits x (B+d) (46-(B+d))⟩

def snapshot (k : Fin 3) (B : ℕ) (s L : Finset (Fin n)) (r : Ticket) (b : Bucket n) : Shape n :=
  (readBits r B (46-B),fun i =>
    if i ∈ s then snapshotRole k B (if i ∈ L then 4 else 0) r (b i) else ⟨0,0,[]⟩)

theorem snapshotVisit (d : ℕ) (x : Ticket) :
    visit k B ⟨(Event.path k r).site B,false⟩ (snapshotRole k B d r x) x := by
  refine ⟨?_,(readBitsOk x (B+d) (46-(B+d))).2⟩
  simp only [snapshotRole,FrameOf.atSite,Geometry.same,Int.emod_emod]

def seenTest (B : ℕ) (s : Finset (Fin n)) (P : Ticket → Bucket n → Prop)
    (d : DrawRanks n) := ∃ r b, P r b ∧ retained B r b s d

theorem seenFuture (P : Ticket → Bucket n → Prop) : futureOnly (B/4) (seenTest B s P) := by
  have go (u v : DrawRanks n) (x : sameLate (B/4) u.1 v.1)
      (a : ∀ i, sameLate (B/4) (u.2 i) (v.2 i)) :
      seenTest B s P u → seenTest B s P v := by
    rintro ⟨r,b,p,c,g⟩
    exact ⟨r,b,p,⟨c.1.trans x.1,fun i h => (c.2 i h).trans (x.2 i h)⟩,
      fun j => ⟨(g j).1.trans (a j.val).1,fun i h => ((g j).2 i h).trans ((a j.val).2 i h)⟩⟩
  have back {u v : Rank} (h : sameLate (B/4) u v) : sameLate (B/4) v u :=
    ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩
  exact fun u v x a => ⟨go u v x a,go v u (back x) (fun i => back (a i))⟩

def snapOffer (k : Fin 3) (B : ℕ) (s L : Finset (Fin n)) (P : Ticket → Bucket n → Prop)
    (w : ℚ≥0) (e : Shape n) : Offer n :=
  ⟨e,seenTest B s (fun r b => P r b ∧ snapshot k B s L r b = e),w⟩

theorem snapFits (P : Ticket → Bucket n → Prop) (w : ℚ≥0) (h : P r b) :
    (snapOffer k B s L P w (snapshot k B s L r b)).fits k B s (b,r) := by
  refine ⟨(readBitsOk r B (46-B)).2,?_,r,b,⟨h,rfl⟩,⟨rfl,fun _ _ => rfl⟩,
    fun _ => ⟨rfl,fun _ _ => rfl⟩⟩
  intro i hi
  simp only [snapOffer,snapshot,if_pos hi]
  exact snapshotVisit _ _

theorem snapValid (P : Ticket → Bucket n → Prop) (w : ℚ≥0) (sub : L ⊆ s) (stop : B ≤ 32) :
    (snapOffer k B s L P w (snapshot k B s L r b)).Valid B s L := by
  refine ⟨?_,seenFuture _,?_,?_⟩
  · intro i hi
    simp only [snapOffer,snapshot,if_pos (sub hi),if_pos hi,snapshotRole,le_refl]
  · change B + (readBits r B (46-B)).length ≤ 46
    rw [(readBitsOk ..).1]
    omega
  intro i hi
  simp only [snapOffer,snapshot,if_pos hi,snapshotRole,(readBitsOk _ _ _).1]
  split <;> omega

#print axioms snapFits
#print axioms snapValid
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
