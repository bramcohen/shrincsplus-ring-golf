import HeavyOwnerRecords2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

def prior (a : Fin 5) : Fin 4 := ⟨(a.val-1)%4,by omega⟩

def ordinary {c m : ℕ} {f : Option (Fin 4)} : Positions c m f → Bool
  | .inr (.inl _) => true
  | _ => false

def requested {R : Type} (b : Read.Word) (u : Draw R) (add : Bool) :=
  let J := Read.reads u.1 b u.2.2
  if add then insert (prior u.1) J else J

variable (v : Data) (z : Fin 11) (l : Entry) (f : Option (Fin 4))
  (b : Read.Word) (x : Sample z l f)

def localBits (a : Lane l f) := requested b (x.2 a) (ordinary (f:=f) a)

theorem local_size (ok : x.2 ∈ pool v k z l f b) (a : Lane l f) :
    (localBits z l f b x a).card = (Read.reads (x.2 a).1 b (x.2 a).2.2).card +
      (ordinary (f:=f) a).toNat := by
  have h := (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp ok).1 a)).1
  unfold localBits requested
  dsimp only
  split
  · rename_i e
    rw [e,Bool.toNat_true,card_insert_of_notMem]
    have pos : 0 < (x.2 a).1.val := by
      rcases a with i|(i|i)
      · simp [ordinary] at e
      · obtain ⟨j,_,hj⟩ := mem_image.mp h
        rw [← hj,enter,Fin.val_succ]
        omega
      simp [ordinary] at e
    intro hi
    have low := (mem_filter.mp hi).2.1
    simp only [prior] at low
    omega
  · rename_i e
    rw [Bool.eq_false_iff.mpr e,Bool.toNat_false,Nat.add_zero]

theorem local_total (ok : x.2 ∈ pool v k z l f b) :
    (∑ a, (localBits z l f b x a).card) =
      Meeting.readTotal b x.2 + (Histories.block v k z l f).extra := by
  simp_rw [local_size k v z l f b x ok]
  rw [sum_add_distrib,Meeting.readTotal]
  congr 1
  have eq : f.isSome.toNat = compulsory f := by cases f <;> rfl
  simp [Lane,Positions,Fintype.sum_sum_type,ordinary,Histories.block,
    _root_.Uniform2752.Heavy.Middle.Contact.Block.extra,eq]

end Target.Owners

#print axioms Target.Owners.local_size
#print axioms Target.Owners.local_total
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
