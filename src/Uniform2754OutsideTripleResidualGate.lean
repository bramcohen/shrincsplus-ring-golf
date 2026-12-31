import Uniform2754OutsideTripleResidualAge
import Uniform2754OutsideTripleResidualSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def minLoad (k j : ℕ) : ℕ :=
 match k+j with
 | 0 => 29
 | 1 => 28
 | 2 => 16
 | 3 => 8
 | 4 => 4
 | _ => 3
private def checkLoad (k j n : ℕ) :=
 let h := 6-(k+j)
 decide (3 ≤ n → n < minLoad k j →
  Wave.window n (cap n) (46-(j+1+h)) (2^h) < 2^h)
private theorem checkedLoad : (List.range 3).all (fun k => (List.range 5).all
 (fun j => (List.range 29).all (checkLoad k j))) = true := by decide +kernel
theorem loadFloor {k : Fin 3} {n j : ℕ} {a : Bucket n} {r : Ticket}
  (e : deepAt j k n a r) (hi : n ≤ 28) : minLoad k.val j ≤ n := by
 have lo := needTriple k a r e
 by_contra bad
 have low : k.val+j < 5 := by
  by_contra b
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k.val+j by omega)
  have eq : minLoad k.val j = 3 := by
   unfold minLoad
   rw [hd,Nat.add_comm 5]
   rfl
  omega
 have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkedLoad
  k.val (List.mem_range.mpr k.isLt)) j (List.mem_range.mpr (by omega))) n
  (List.mem_range.mpr (by omega))
 exact earlyNoDeep (h:=6-(k.val+j)) hi (by omega)
  (of_decide_eq_true q lo (by omega)) e
#print axioms loadFloor
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
