import Uniform2754ChainRepairFourBase
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Forty
open PhysicalRanks Paired
variable {a : Fin n → Contacts.Path} {T : Finset (Fin n)}
  {v : DrawRanks n} {b : Bonus n} {l : Rows (Fin n)} {f : Fin 4 → Fin n}

def cut (l : Rows (Fin n)) : Rows (Fin n) := fun d => if 4≤d.val then l d else []

theorem cut_mem {d : Fin 8} {m : Mark (Fin n)} : m∈cut l d ↔ 4≤d.val ∧ m∈l d := by
  by_cases h : 4≤d.val <;> simp [cut,h]

theorem cut_keys (e : Function.Injective (fun x : Slot l => (item l x).key)) :
    Function.Injective (fun x : Slot (cut l) => (item (cut l) x).key) := by
  have bound (x : Slot (cut l)) : x.2.val < (l x.1).length := by
    have g := (cut_mem.mp (List.get_mem _ x.2)).1
    simpa only [cut,if_pos g] using x.2.isLt
  let g : Slot (cut l) → Slot l := fun x => ⟨x.1,x.2.val,bound x⟩
  have same (x : Slot (cut l)) : item l (g x) = item (cut l) x := by
    have z := (cut_mem.mp (List.get_mem _ x.2)).1
    simp [item,g,List.get_eq_getElem,cut,z]
  intro x y h
  have eq : g x=g y := e (by simp only [same]; exact h)
  have a : x.1=y.1 := congrArg (fun z : Slot l => z.1) eq
  have c : x.2.val=y.2.val := congrArg (fun z : Slot l => z.2.val) eq
  rcases x with ⟨d,x⟩
  rcases y with ⟨j,y⟩
  change d=j at a
  subst j
  exact congrArg (Sigma.mk d) (Fin.ext c)

end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
