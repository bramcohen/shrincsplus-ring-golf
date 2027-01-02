import Uniform2752LargeSweepEncoding

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

variable {q : ℕ}

def incoming (c : Tests q) (a : Bucket q) (r : Ticket) (b : Fin 11) : ℕ :=
  if hb : b.val = 0 then (hits (c.first r) a).card
  else following c a r ⟨b.val-1,by omega⟩

def arrivals11 (c : Tests q) (a : Bucket q) (r : Ticket) (b : Fin 11) :=
  (hits (c.edge r b) a).card

def active (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :=
  centralLabels (fun l => Event.path k (a l)) (Event.path k r) (4*b.val)

theorem following_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    following (MiddleBand.physical k q) a r b = (active k a r b 4).card := by
  unfold following
  split
  · rename_i hb
    simp only [active,centralLabels,hb,mul_zero,zero_add,MiddleBand.physical,hits,visit,mem_filter,mem_univ,true_and]
  · rename_i hn
    have eq : 8 + 4 * (b.val-1) = 4*b.val+4 := by omega
    simp only [active,centralLabels,MiddleBand.physical,hits,boundary,eq,visit,mem_filter,mem_univ,true_and]

theorem incoming_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    incoming (MiddleBand.physical k q) a r b = (active k a r b 0).card := by
  unfold incoming
  split
  · rename_i hb
    simp only [active,centralLabels,hb,mul_zero,zero_add,MiddleBand.physical,hits,visit,mem_filter,mem_univ,true_and]
  · rename_i hn
    rw [following_eq]
    have eq : 4*(b.val-1)+4 = 4*b.val := by omega
    simp only [active,centralLabels,add_zero,eq]

theorem arrivals11_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    arrivals11 (MiddleBand.physical k q) a r b =
      ((range 4).biUnion fun i => active k a r b (i+1) \ active k a r b i).card := by
  unfold arrivals11
  apply congrArg Finset.card
  ext l
  simp only [MiddleBand.physical,hits,mem_filter,mem_univ,true_and,block_arrivals,mem_biUnion,
    arrival,mem_range,mem_sdiff,active,centralLabels,← Nat.add_assoc]
  constructor
  · rintro ⟨i,ne,eq⟩
    exact ⟨i.val,i.isLt,eq,ne⟩
  · rintro ⟨i,hi,eq,ne⟩
    exact ⟨⟨i,hi⟩,ne,eq⟩

theorem count_balance (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :
    incoming (MiddleBand.physical k q) a r b + arrivals11 (MiddleBand.physical k q) a r b =
      following (MiddleBand.physical k q) a r b +
        ∑ i ∈ range 4, (active k a r b i \ active k a r b (i+1)).card := by
  rw [incoming_eq,arrivals11_eq,following_eq]
  exact flow (active k a r b) (central_run _ _ _) 4 le_rfl

#print axioms count_balance
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
