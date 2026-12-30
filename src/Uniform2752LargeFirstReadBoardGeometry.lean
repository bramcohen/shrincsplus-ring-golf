import Uniform2752LargeFirstReadBoardOrigin
import Uniform2752LargeFirstReadTagRoot

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 250000
open BoundaryFrame UnionLaw Contacts.Sieve.Large Contacts.Sieve.Small
open Uniform2752InteriorBandTariff
namespace Board

open Donor

variable {H N : Type} {B : Finset (ℕ × ℕ)} {h : ℕ} {t : Timeline} {c : Change}
    [DecidableEq H] [DecidableEq N]

theorem paid_disjoint {A C : Finset (ℕ × ℕ)} (hAC : Disjoint A C) :
    Disjoint (ordinary B A : Finset (Board t c H (↥B) N h)) (ordinary B C) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,e⟩ := mem_image.mp hw
  have eq : b = a := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj e))
  subst b
  exact disjoint_left.mp hAC (mem_filter.mp ha).2 (mem_filter.mp hb).2

def framed (w : Path) (s : ℕ) (v : Interval) : Prop :=
  ∃ a ≤ 9, v.finish = s+a ∧ v.start = s+a ∧ v.src = v.dst ∧ placed w s a v.src

theorem edge_date {X : Type} {loc : X → Interval} {w : Path} {i z : ℕ} {x y : X}
    (left : framed w i (loc x)) (right : framed w z (loc y))
    (edge : Board.eligible loc x y) : i < z := by
  obtain ⟨a,_,fx,_,eq,hx⟩ := left
  obtain ⟨b,hb,_,sy,_,hy⟩ := right
  have pl : placed w i a (loc x).dst := eq ▸ hx
  exact (earlier_of_placed w i a z b (leg (loc x) (loc y)) pl hy fx sy hb edge.2).1

variable {q : ℕ} {P : Plan q} {D : Finset (Bundle P)} {U : Finset ℕ}
  {y : Bundle P} (hy : y ∈ D) {w : Path} {j : ℕ} {T : ℕ → Terms}
  {n : ↥U → Refresh.Pick} (mem : n ∈ plans w U j T)

abbrev Keys {α : Type} (V : Finset α) := ↥V

local notation "X" => Board t c (Markers D) (Keys B) N h
local notation "sites" => unionChoice (firstSites D : Bundle P → Finset X)
  (fun (i : Keys U) m => ordinary B (pickSites w (Subtype.val i) m)) (y,n)

include hy mem in
theorem separated (i z : Unit ⊕ ↥U) (lt : slotIndex j U z < slotIndex j U i) :
    Disjoint (sites z) (sites i) := by
  rcases i with i|i <;> rcases z with z|z
  · exact (lt_irrefl j lt).elim
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨a,rfl⟩ := mem_firstSites hy hv'
    obtain ⟨_,_,e⟩ := mem_image.mp hv
    simp [paid,mark] at e
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨a,rfl⟩ := mem_firstSites hy hv
    obtain ⟨_,_,e⟩ := mem_image.mp hv'
    simp [paid,mark] at e
  · exact paid_disjoint (pick_disjoint (show z.val < i.val from lt)
      (Fintype.mem_piFinset.mp mem z) (Fintype.mem_piFinset.mp mem i))

include hy mem in
theorem in_frame (loc : X → Interval)
    (first : ∀ v, loc (mark v) = marked w j v)
    (rest : ∀ v, loc (paid v) = pointOf v)
    (en : Enumerated y.1) (small : y.2 ∈ Contacts.Sieve.Small.supported (P.len y.1) univ)
    (i : Unit ⊕ ↥U) (x : X) (hx : x ∈ sites i) :
    framed w (slotIndex j U i) (loc x) := by
  cases i with
  | inl =>
    obtain ⟨a,rfl⟩ := mem_firstSites hy hx
    rw [first]
    change framed w j (atMarker w j y a)
    obtain ⟨d,hd,eq,hp⟩ := marker_position w j y en small a
    exact ⟨d,hd,congrArg Interval.finish eq,congrArg Interval.start eq,rfl,hp⟩
  | inr i =>
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [rest]
    obtain ⟨d,hd,eq,hp⟩ :=
      (pick_rooted (Fintype.mem_piFinset.mp mem i) (mem_filter.mp hv).2).1
    exact ⟨d,hd,eq.symm,eq.symm,rfl,hp⟩

#print axioms separated
#print axioms in_frame
#print axioms edge_date
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
