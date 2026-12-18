import Uniform2754HighSourceOrbitFirstRoleFirstPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
namespace AnyCut
variable {B u : ℕ} {v : Role} {s : Site} {b : Bool}

theorem pairBound (e : firstContact k B r x v) (l : B≤u) (h : u≤45)
    (p : Geometry.reaches ((Event.path k r).site B).val (u-B) s.val)
    (hit : Pair ((Event.path k x).site u) (step s b)) : B + v.lag ≤ u := by
  by_contra far
  have d : u-B ≤ 10 := by have := lagBound e;omega
  have q : ∃ w,contact k B r x w ∧ w.lag ≤ u-B := by
    obtain ⟨a,lo,hi,eq⟩ := p
    have t := size_mono d
    rw [show size 10=1024 by decide] at t
    unfold Geometry.same at eq
    by_cases m : (Event.path k x).site u=s
    · apply landed k B r x (u-B) (by omega) d
      unfold residue shift
      rw [Nat.add_sub_of_le l,m]
      omega
    have a1 := (Seam.alternate m hit).2
    have c : 1024≤residue k B r x (u-B) ∧
        residue k B r x (u-B)≤1024+size (u-B) := by
      unfold residue shift
      rw [Nat.add_sub_of_le l]
      rcases a1 with p|p <;> unfold Geometry.same at p <;> omega
    obtain ⟨w,z,g⟩ := realized k B r x (u-B) (by omega) (Or.inr c)
    exact ⟨w,z,g.le⟩
  obtain ⟨w,z,g⟩ := q
  have := e.2.1 w z
  omega

theorem primaryReach (k : Fin 3) (r : Ticket) (l : B≤u) :
    Geometry.reaches ((Event.path k r).site B).val (u-B) ((Event.path k r).site u).val := by
  let w := Event.path k r
  simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows B (u-B)

theorem directBound (e : firstContact k B r x v) (l : B≤u) (h : u≤45)
    (a : directBit k r x u) : B+v.lag ≤ u := by
  apply pairBound (b:= !((Event.path k r).dir u)) e l h (primaryReach _ _ l)
  change Pair ((Event.path k x).site u) (Sibling (Event.path k r) u)
  rcases a with ⟨_,z⟩|⟨_,z,_⟩
  · change (Event.path k x).site (u+1)=Sibling _ _ at z
    rw [Path.follows] at z
    exact z ▸ pairStep _ _
  change step ((Event.path k x).site u) _=Sibling _ _ at z
  exact z ▸ pairStep _ _

theorem guardBound (e : firstContact k B r x v) (l : B≤44)
    (a : GuardR (Event.terminal k x) (Event.terminal k r)) : B+v.lag ≤ 44 := by
  apply pairBound (b:= !((Event.path k r).dir 44)) e l (by decide) (primaryReach _ _ l)
  rcases a with z|⟨z,_⟩
  · change step ((Event.path k x).site 44) _=step ((Event.path k r).site 44) _ at z
    exact z ▸ pairStep _ _
  change step ((Event.path k x).site 44) _=step ((Event.path k r).site 44) _ at z
  exact z ▸ pairStep _ _
#print axioms pairBound
#print axioms directBound
#print axioms guardBound
end AnyCut
end Suffix
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B t i : ℕ} {s : Site} {v : Role}
def siteAt (z : ℤ) : Site := ⟨(z%2049).toNat,by omega⟩
def normal (s : Site) (B t : ℕ) (x : Site) : Site :=
  siteAt ((x.val:ℤ) - size (t-B)*s.val)

theorem normalStep (s : Site) (l : B ≤ t) (x : Site) (b : Bool) :
    normal s B (t+1) (step x b) = step (normal s B t x) b := by
  apply Fin.ext
  unfold normal
  rw [show t+1-B=t-B+1 by omega,size_succ,mul_assoc]
  simp only [siteAt,step]
  omega

theorem normalEq (s : Site) (B t : ℕ) (x y : Site) :
    normal s B t x=normal s B t y ↔ x=y := by
  rw [Fin.ext_iff,Fin.ext_iff]
  simp only [normal,siteAt]
  omega

theorem normalPair (s : Site) (l : B≤t) (x y : Site) :
    Pair (normal s B t x) (normal s B (t+1) y) ↔ Pair x y := by
  rw [Pair,Pair,←normalStep s l x false,←normalStep s l x true,normalEq,normalEq]

def direction (v : Role) (i : ℕ) := v.bits[i]?.getD false
def walk (v : Role) : ℕ → Site
  | 0 => siteAt v.offset
  | i+1 => step (walk v i) (direction v i)
def loc (B : ℕ) (v : Role) (t : ℕ) := walk v (t-(B+v.lag))
def turnAt (B : ℕ) (v : Role) (t : ℕ) := direction v (t-(B+v.lag))
def tracks (k : Fin 3) (s : Site) (B : ℕ) (v : Role) (x : Ticket) :=
  B+v.lag+v.bits.length=46 ∧ visit k B ⟨s,false⟩ v x

theorem turnsAt {ys : List Bool} (e : turns x t ys) (l : i < ys.length) :
    ys[i]?.getD false=Event.turn x (t+i) := by
  induction ys generalizing i t with
  | nil => simp at l
  | cons b ys ih =>
    rw [turns] at e
    cases i with
    | zero => simpa using e.1.symm
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega]
      simpa using ih e.2 (i:=i) (by simpa using l)

theorem tracks.dir (a : tracks k s B v x) (l : B+v.lag≤t) (h : t<46) :
    turnAt B v t = (Event.path k x).dir t := by
  have g := a.1
  unfold turnAt direction
  rw [turnsAt a.2.2 (by omega), Nat.add_sub_of_le l]
  rfl

theorem tracks.pos (a : tracks k s B v x) (l : B+v.lag≤t) (h : t≤46) :
    loc B v t = normal s B t ((Event.path k x).site t) := by
  induction t,l using Nat.le_induction with
  | base =>
    have u := a.2.1
    simp only [FrameOf.atSite,Geometry.same,Geometry.orient,Bool.false_eq_true,if_false] at u
    apply Fin.ext
    simp only [loc,tsub_self,walk,normal,Nat.add_sub_cancel_left,siteAt]
    omega
  | succ t p ih =>
    have y := a.dir p (by omega)
    have z := ih (by omega)
    rw [Path.follows,normalStep _ (by omega),←y,←z]
    unfold loc turnAt
    rw [show t+1-(B+v.lag)=t-(B+v.lag)+1 by omega,walk]

def origin (bits : List Bool) : Role := ⟨0,0,bits⟩
theorem targetTracks (k : Fin 3) (x : Ticket) (l : B≤46) :
    tracks k ((Event.path k x).site B) B (origin (readBits x B (46-B))) x := by
  obtain ⟨a,b⟩ := readBitsOk x B (46-B)
  exact ⟨by dsimp only [origin];omega,FrameOf.zeroSite _,b⟩
#print axioms tracks.pos
#print axioms targetTracks
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
