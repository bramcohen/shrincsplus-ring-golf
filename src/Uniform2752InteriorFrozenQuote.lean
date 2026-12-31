import Uniform2752InteriorMenuTrace

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}

theorem frozen_mass (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {c : Case} (hc : c ∈ cases selected k q) (u : Program.Trace State 11)
    {x : Desc k q} (hx : x ∈ members (drawSource k q lo hi (traceRate k q lo hi Q)).family c u)
    (a : Bucket q) (r : Ticket) :
    (drawSource k q lo hi (traceRate k q lo hi Q)).family.mass x a r =
      (fromTickets k q lo hi (menuAt q (Q c u))).family.mass x a r := by
  have hu : trace c x = u := (mem_filter.mp hx).2
  have hm : (descKey x).Matches selected k q c :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  by_cases h : traceRate k q lo hi Q a r = Q c u
  · have data : (drawSource k q lo hi (traceRate k q lo hi Q)).family.data a r =
        (fromTickets k q lo hi (menuAt q (Q c u))).family.data a r := by
      change (onTape k a r (placement k a r)
        (menuAt q (traceRate k q lo hi Q a r))).draw a r hi =
        (onTape k a r (placement k a r) (menuAt q (Q c u))).draw a r hi
      rw [h]
    unfold Family.mass
    rw [data] <;> rfl
  have zero (R : Bucket q → Ticket → ℕ) :
      (drawSource k q lo hi R).family.mass x a r = 0 := by
    by_contra nz
    exact h ((traceRate_eq lo hi Q hc hm (R := R) nz).trans (congrArg (Q c) hu))
  exact (zero (traceRate k q lo hi Q)).trans (zero (fun _ _ => Q c u)).symm

theorem frozen_split (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {c : Case} (hc : c ∈ cases selected k q) (u : Program.Trace State 11)
    {B : Fin 11 → Type} [∀ i, Fintype (B i)] {Y : Type}
    (code : Desc k q → Bucket q → Ticket → ∀ i, B i)
    (pair : Desc k q → Bucket q → Ticket → Y) (z : ∀ i, B i) (y : Y) :
    splitDraw (drawSource k q lo hi (traceRate k q lo hi Q)).family c u code pair z y =
      splitDraw (fromTickets k q lo hi (menuAt q (Q c u))).family c u code pair z y := by
  funext a r
  unfold splitDraw
  apply sum_congr
  · ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hx, hz, nz⟩, hp⟩
      exact ⟨⟨hx, hz, fun h => nz ((frozen_mass lo hi Q hc u hx a r).trans h)⟩, hp⟩
    · rintro ⟨⟨hx, hz, nz⟩, hp⟩
      exact ⟨⟨hx, hz, fun h => nz ((frozen_mass lo hi Q hc u hx a r).symm.trans h)⟩, hp⟩
  intro x hx
  exact frozen_mass lo hi Q hc u (mem_filter.mp (mem_filter.mp hx).1).1 a r

theorem frozen_supported (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {c : Case} (hc : c ∈ cases selected k q) (u : Program.Trace State 11) :
    supported (drawSource k q lo hi (traceRate k q lo hi Q)).family c u ↔
      supported (fromTickets k q lo hi (menuAt q (Q c u))).family c u := by
  constructor
  · rintro ⟨x, hx, a, r, nz⟩
    exact ⟨x, hx, a, r, fun h => nz ((frozen_mass lo hi Q hc u hx a r).trans h)⟩
  · rintro ⟨x, hx, a, r, nz⟩
    exact ⟨x, hx, a, r, fun h => nz ((frozen_mass lo hi Q hc u hx a r).symm.trans h)⟩

def thawQuote (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {c : Case} (hc : c ∈ cases selected k q) (u : Program.Trace State 11)
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted (fromTickets k q lo hi (menuAt q (Q c u))) c u g w B) :
    Quoted (drawSource k q lo hi (traceRate k q lo hi Q)) c u g w B where
  law := d.law
  fit := d.fit
  code := d.code
  price z initial h o := by
    obtain ⟨cost, token, bound⟩ := d.price z initial h o
    refine ⟨cost, ?_, bound⟩
    rw [frozen_split lo hi Q hc u]
    exact token

#print axioms frozen_mass
#print axioms frozen_split
#print axioms frozen_supported
#print axioms thawQuote
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
