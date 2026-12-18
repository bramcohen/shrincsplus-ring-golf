import Uniform2754HighSourceOrbitFirstRoleReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
namespace BatchPlan
variable (d : BatchPlan n k r j i y xs)

theorem compact {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (P : X → Y → Prop) (A : X → Y → Z → Prop) (ok : ∀ x y,P x y → ∃ z,A x y z) :
    ∃ U : Finset Z, (∀ x y,P x y → ∃ z∈U,A x y z) ∧
      ∀ z∈U,∃ x y,P x y ∧ A x y z := by
  let F := fun p : {p : X × Y // P p.1 p.2} => (ok _ _ p.property).choose
  refine ⟨univ.image F,?_,?_⟩
  · intro x y e
    let p : {p : X × Y // P p.1 p.2} := ⟨(x,y),e⟩
    exact ⟨F p,mem_image_of_mem F (mem_univ p),(ok x y e).choose_spec⟩
  intro z h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact ⟨_,_,p.property,(ok _ _ p.property).choose_spec⟩

def actual (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Cell n k (j+12)) :=
    c.row (adjusted j i k r y d.w) d.w.width x b ∧
    ∃ (sub : s⊆slotsHere d.w.width d.w.depth)
      (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n)
      (e : d.ready x b S v a), c=d.make sub e

def applied (s : Finset Spot) (x : Ticket) (b : Bucket n) :=
  s⊆slotsHere d.w.width d.w.depth ∧ d.permit s x b

theorem printed (s : Finset Spot) (x : Ticket) (b : Bucket n) (u : d.applied s x b) :
    ∃ c,d.actual s x b c := by
  obtain ⟨S,v,a,e⟩ := d.extract u.2
  exact ⟨_,d.emitted u.1 e u.2,u.1,S,v,a,e,rfl⟩

def book (s : Finset Spot) : Finset (Cell n k (j+12)) :=
  (compact (d.applied s) (d.actual s) (d.printed s)).choose

theorem bookCover (s : Finset Spot) (sub : s⊆slotsHere d.w.width d.w.depth)
    (x : Ticket) (b : Bucket n) (p : d.permit s x b) :
    ∃ c∈d.book s,c.row (adjusted j i k r y d.w) d.w.width x b := by
  obtain ⟨c,v,m⟩ := (compact (d.applied s) (d.actual s) (d.printed s)).choose_spec.1 x b ⟨sub,p⟩
  exact ⟨c,v,m.1⟩

theorem bookActual (s : Finset Spot) (c : Cell n k (j+12)) (m : c∈d.book s) :
    ∃ x b,d.applied s x b ∧ d.actual s x b c :=
  (compact (d.applied s) (d.actual s) (d.printed s)).choose_spec.2 c m

def cost (q : ℚ) :=
  ∑ s∈(slotsHere d.w.width d.w.depth).powerset, factor q d.w.width d.w.depth s *
    ∑ c∈d.book s,c.cost (adjusted j i k r y d.w) d.w.width

theorem complete {q : ℚ} (hq : 1≤q) :
    q^(need n (j+12) d.w.depth d.w.width)*avg (fun x => probability (d.beginAt x)) ≤ d.cost q := by
  exact terminalBill (I:=fun _ => Cell n k (j+12)) hq d.w d.cut d.beginAt
    (fun _ _ h => h.2.2) d.book (fun _ c => c)
    (fun s sub x b e a => d.bookCover s sub x b ⟨e,a⟩)
#print axioms complete
end BatchPlan
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
