import Uniform2754OrdinaryHistoryProbeRimMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

theorem sameBit (xs : List Bool) (b r : Bool) :
    ordinal xs+b.toNat=offset xs.length r ↔
      xs++[b] = List.replicate (xs.length+1) r := by
  have q := Seam.Tree.small xs
  have l (s : Bool) : (List.replicate (xs.length+1) s).length=(xs++[b]).length := by simp
  have z := Seam.Tree.ones (xs.length+1)
  rw [pow_succ] at z
  constructor
  · intro h
    apply sameOrdinal _ _ (l _).symm
    rw [appendLast]
    cases r <;> cases b <;> simp only [offset,Seam.Tree.zeros,Bool.toNat_false,Bool.toNat_true,
      one_mul,zero_mul] at h ⊢ <;> omega
  intro h
  have e := congrArg ordinal h
  rw [appendLast] at e
  cases r <;> cases b <;> simp only [offset,Seam.Tree.zeros,Bool.toNat_false,Bool.toNat_true,
    one_mul,zero_mul] at e ⊢ <;> omega

theorem rimIff (ys : List Bool) (t : ℕ) (x : Site) (r : Bool)
    (h : n < ys.length) (k : n ≤ 9) :
    trace ys t x (t+n)=mark x n (offset n r) ↔
    ∃ z,ys=List.replicate (n+1) r ++ z := by
  obtain ⟨xs,b,z,rfl,g⟩ := cutList ys _ h
  subst n
  rw [traced]
  have m := Seam.Tree.small xs
  have q : b.toNat ≤ 1 := by cases b <;> decide
  constructor
  · intro e
    have v := (sameBit xs b r).mp (distinct k (by omega) (by cases r <;> simp [offset]) e)
    exact ⟨z,by rw [←v];simp⟩
  rintro ⟨u,l⟩
  have v : xs++[b]++z=List.replicate (xs.length+1) r ++ u := by simpa using l
  have m := congrArg (List.take (xs.length+1)) v
  have i : List.take (xs++[b]).length (xs++[b]++z) = xs++[b] := List.take_left
  have j : List.take (List.replicate (xs.length+1) r).length
      (List.replicate (xs.length+1) r ++ u) = List.replicate (xs.length+1) r := List.take_left
  rw [List.length_append,List.length_singleton] at i
  rw [List.length_replicate] at j
  rw [(sameBit xs b r).mpr (i.symm.trans (m.trans j))]
#print axioms rimIff
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
