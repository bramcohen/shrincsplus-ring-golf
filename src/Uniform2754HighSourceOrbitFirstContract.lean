import Uniform2754HighSourceOrbitFirstEvent
import Uniform2754HighSourceOrbitFirstGate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
section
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

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
variable (n j : ℕ) (i : Fin 63) (k : Fin 3) (r : Ticket) (y : ℤ)

def sideLists (b : Bucket n) : List (Mark (Fin n)) :=
  if e : piece j i k r y b then e.2.choose ++ e.2.choose_spec.choose else []

def choices :=
  (univ.filter (piece (n:=n) j i k r y)).image (sideLists n j i k r y)

theorem listed {b : Bucket n} (h : piece j i k r y b) :
    sideLists n j i k r y b ∈ choices n j i k r y :=
  mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem follows {b : Bucket n} (h : piece j i k r y b) :
    shape k (Event.path k r) j (sideLists n j i k r y b) b := by
  let D := profile (firstFrame k r j) (Event.tapes k b) (j+1) 11
  have s := h.2.choose_spec.choose_spec.1
  intro z hz
  rw [sideLists,dif_pos h] at hz
  have a : D.allowed z := by
    rcases List.mem_append.mp hz with h1|h2
    · exact (Band.sided s.before z h1).1
    exact (Band.sided s.after z h2).1
  exact a.2.2.2

theorem menuLength {xs} (m : xs∈choices n j i k r y) : xs.length ≤ n+2 := by
  obtain ⟨b,h,rfl⟩ := mem_image.mp m
  have w := (mem_filter.mp h).2
  rw [sideLists,dif_pos w,List.length_append]
  exact w.2.choose_spec.choose_spec.2.1

theorem cohort (rate : Pattern → Fin n → ℚ) (mass : Pattern → ℚ)
    (pos : ∀ u a,0 ≤ rate u a) (nn : ∀ u,0 ≤ mass u)
    (each : ∀ xs∈choices n j i k r y, probability (fun b =>
        piece j i k r y b ∧ shape k (Event.path k r) j xs b) ≤
      mass (code xs) * (∏ a∈owners xs,rate (code xs) a) * returnPrice xs) :
    probability (piece (n:=n) j i k r y) ≤
      ∑ u∈(choices n j i k r y).image code,
        mass u * (1/2:ℚ)^u.bits * orderedCost univ (rate u) u.degree := by
  refine bucketUnion _ _ (fitsPattern k r j (choices n j i k r y) (piece j i k r y)) _ ?_ ?_
  · intro b h
    have m := listed n j i k r y h
    exact ⟨_,mem_image_of_mem code m,h,_,m,rfl,follows n j i k r y h⟩
  intro u _
  exact patternPrice k r j _ _ u (rate u) (mass u) (pos u) (nn u) (fun xs m e => by
    have w := each xs m
    rw [e] at w
    exact w)
#print axioms cohort
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
abbrev Demand (n : ℕ) := List (Mark (Fin n))
variable (n j : ℕ) (i : Fin 63) (k : Fin 3) (r : Ticket) (y : ℤ)

def incident (xs : Demand n) (b : Bucket n) :=
  piece j i k r y b ∧ shape k (Event.path k r) j xs b

variable (w : WindowPlan j i)
def adjusted := frameHere (firstFrame k r j) (y+w.offset)
def payment (xs : Demand n) (q o c : ℚ) (z : Fin n → Spot → ℚ) :=
  let U := slotsHere w.width w.depth
  let d := delta q w.width w.depth
  c * (Extra.base o d U * Extra.bumps o d z U (names xs)) /
    q^(need n (j+12) w.depth w.width)

structure Input (xs : Demand n) where
  q : ℚ
  o : ℚ
  c : ℚ
  z : Fin n → Spot → ℚ
  hq : 1 ≤ q
  ho : 0 ≤ o
  hc : 0 ≤ c
  hz : ∀ a x,0 ≤ z a x
  terms : ∀ s ⊆ slotsHere w.width w.depth,
    gate (adjusted j i k r y w) k (j+12) w.width o z (names xs)
        (incident n j i k r y xs) univ s c

theorem assigned (xs : Demand n) (d : Input n j i k r y w xs) :
    probability (incident n j i k r y xs) ≤ payment n j i w xs d.q d.o d.c d.z := by
  have qq : 0 < d.q := zero_lt_one.trans_le d.hq
  unfold payment
  dsimp only
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact priced d.hq d.ho d.hc d.hz _ k _ (fun b x =>
    central w.left w.inside w.right w.time w.space x.1) d.terms

theorem perStart (rate : Pattern → Fin n → ℚ) (mass : Pattern → ℚ)
    (pos : ∀ u a,0 ≤ rate u a) (nn : ∀ u, 0 ≤ mass u)
    (book : ∀ xs∈choices n j i k r y, ∃ d : Input n j i k r y w xs,
      payment n j i w xs d.q d.o d.c d.z ≤
        mass (code xs) * (∏ a∈owners xs,rate (code xs) a) * returnPrice xs) :
    probability (piece (n:=n) j i k r y) ≤
      ∑ u∈(choices n j i k r y).image code,
        mass u * (1/2:ℚ)^u.bits * orderedCost univ (rate u) u.degree := by
  refine cohort n j i k r y rate mass pos nn ?_
  intro xs hx
  obtain ⟨d,pay⟩ := book xs hx
  exact (assigned n j i k r y w xs d).trans pay
#print axioms perStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
