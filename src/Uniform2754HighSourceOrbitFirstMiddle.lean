import Uniform2754HighSourceOrbitFirstPricing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def frameHere (f : FrameOf) (y : ℤ) : FrameOf :=
  if h : ∃ x, f.atSite 11 x y then ⟨h.choose,f.reverse⟩ else f

theorem sameFrame {y : ℤ} {v : FrameOf} (rev : v.reverse=f.reverse) (e : f.atSite 11 v.site y) :
    frameHere f y = v := by
  have a : ∃ x,f.atSite 11 x y := ⟨v.site,e⟩
  rw [frameHere,dif_pos a,FrameOf.siteUnique a.choose_spec e,←rev]

def starts (i : Fin 63) := Icc (0:ℤ) (2048-((i.val:ℤ)+1))

def piece (j : ℕ) (i : Fin 63) (k : Fin 3) (r : Ticket) (y : ℤ) (b : Bucket n) :=
  let g := (i.val+1:ℤ)
  let f := firstFrame k r j
  let p := Event.tapes k b
  lengthEvent j i k n b r ∧
    ∃ xs ys, Split f p (j+1) y g xs ys ∧ xs.length+ys.length ≤ n+2 ∧ subQuote n (j+1) g f p y

theorem pieces (j : ℕ) (i : Fin 63) (k : Fin 3) (r : Ticket) (b : Bucket n)
    (v : lengthEvent j i k n b r) : ∃ y∈starts i, piece j i k r y b := by
  obtain ⟨y,xs,ys,s,l,z⟩ := v.2.2.2
  exact ⟨y,mem_Icc.mpr ⟨s.start,le_sub_iff_add_le.mpr s.bound⟩,v,xs,ys,s,l,z⟩

theorem central {j : ℕ} {i : Fin 63} {k : Fin 3} {r : Ticket} {y o w : ℤ}
    (a : 0 ≤ o) (b : 0 < w) (c : o+w ≤ (i.val+1:ℤ))
    (d : j+12+h ≤ 46) (e : w*size h ≤ 1024)
    {z : Bucket n} (valid : piece j i k r y z) :
    Survives (frameHere (firstFrame k r j) (y+o)) (Event.tapes k z) (j+12) h w := by
  obtain ⟨_,_,_,_,s⟩ := valid.2
  obtain ⟨v,rev,u,roots⟩ := s o w a b c
  rw [sameFrame rev u]
  exact (roots h d e).1

structure WindowPlan (j : ℕ) (i : Fin 63) where
  offset : ℤ
  width : ℤ
  depth : ℕ
  left : 0 ≤ offset
  inside : 0 < width
  right : offset+width ≤ (i.val+1:ℤ)
  time : j+12+depth ≤ 46
  space : width*size depth ≤ 1024

def mid17 (j : ℕ) (e : j < 26) : WindowPlan j 16 :=
  ⟨1,15,6,by decide,by decide,by decide,by omega,by decide⟩
def mid18 (j : ℕ) (e : j < 26) : WindowPlan j 17 :=
  ⟨1,16,6,by decide,by decide,by decide,by omega,by decide⟩
def mid19 (j : ℕ) (e : j < 26) : WindowPlan j 18 :=
  ⟨2,15,6,by decide,by decide,by decide,by omega,by decide⟩

theorem quotePieces (n j : ℕ) (i : Fin 63) (k : Fin 3) (fees : Ticket → ℤ → ℚ)
    (bill : ∀ r y, y∈starts i → probability (piece (n:=n) j i k r y) ≤ fees r y) :
    occurrenceCost (lengthEvent j i) k n ≤ Load.unitCap k * avg (fun r => ∑ y∈starts i, fees r y) :=
  casesCost k n (lengthEvent j i) (fun _ => starts i) (piece j i k) fees (pieces j i k) bill
#print axioms central
#print axioms quotePieces
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
