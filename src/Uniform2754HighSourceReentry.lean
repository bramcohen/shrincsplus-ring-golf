import Uniform2754HighSourceOwners
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {n i h : ℕ} {xs : List (Cover.Mark (Fin n))} {w : Path} {p : Tapes (Fin n)}

def laterStops (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    List Stop :=
  if returns xs a then [⟨i+1+10,p.pos a (i+1+10),none,i+1+10⟩] else []

def shape (k : Fin 3) (w : Path) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (b : Bucket n) :=
  ∀ z ∈ xs, matchesAt k w i z (b z.key)

theorem stopsOK (e : Cover.Complete (siblingFrame w i) p (i+1) h xs) (hh : h≤11)
    (last : i+h≤46) (a : Fin n) :
    legal (i+1+(heads xs a).i) (laterStops p i xs a) := by
  by_cases r : returns xs a
  · obtain ⟨earlier,l,_,_⟩ := returnInfo e hh a r
    simp [legal,laterStops,r,Stop.valid]
    omega
  simp [legal,laterStops,r]

theorem stopCost (p : Tapes (Fin n)) (i : ℕ) (xs : List (Cover.Mark (Fin n))) (a : Fin n) :
    chainPrice (i+1+(heads xs a).i) (laterStops p i xs a) =
      if returns xs a then 1/(2:ℚ)^(10-(heads xs a).i) else 1 := by
  by_cases r : returns xs a
  · simp [laterStops,r,chainPrice,Stop.price];omega
  simp [laterStops,r,chainPrice]

theorem shapeIff (k : Fin 3) (b : Bucket n)
    (e : Cover.Complete (siblingFrame w i) p (i+1) h xs) (hh : h≤11) :
    shape k w i xs b ↔
      (∀ a ∈ owners xs, matchesAt k w i (heads xs a) (b a)) ∧
      ∀ a ∈ owners xs, meetsStops k (laterStops p i xs a) (b a) := by
  constructor
  · intro cover
    constructor
    · intro a ha
      obtain ⟨m,l,_⟩ := headSpec a ha
      have u := cover _ m
      rw [l] at u
      exact u
    intro a ha
    by_cases r : returns xs a
    · rw [laterStops,if_pos r]
      obtain ⟨z,m,key,q⟩ := r
      have t := cover _ m
      have v := (Cover.Band.Trail.after _ e _ m).1.2.2.2
      have site := samePoint t v
      rcases atMostTwo e hh a ha z m key with eq|⟨_,late,_⟩
      · rw [eq] at q;omega
      rw [key,late] at site
      simp [meetsStops,site]
    simp [laterStops,r,meetsStops]
  rintro ⟨first,next⟩ z m
  have a := owns m
  rcases atMostTwo e hh z.key a z m rfl with eq|⟨r,late,_⟩
  · have b := first z.key a
    rw [←eq] at b
    exact b
  have q := next z.key a
  rw [laterStops,if_pos r] at q
  have site := (q _ List.mem_cons_self).1
  have v := (Cover.Band.Trail.after _ e _ m).1.2.2.2
  unfold matchesAt
  rw [late,site]
  rw [late] at v
  exact v
#print axioms shapeIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
