import Uniform2754HighSourceOrbitFirstMiddle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
