import Uniform2754RimArithmeticScaleGuard
import Uniform2754RimArithmeticDef
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open GuardPack
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def mirror (m : ℕ) := if m < 4 then m else if m < 8 then m+4 else
  if m < 12 then m-4 else m

private theorem checkGate : ((List.range 16).all fun m =>
    decide (gate (mirror m) 2 = gate m 3 ∧ gate (mirror m) 3 = gate m 2 ∧
      ((List.range 4).filter (mirror m).testBit).length =
      ((List.range 4).filter m.testBit).length)) = true := by decide +kernel

private theorem checkTable : (GuardPack.table.all fun z => (List.range 16).all fun m =>
    decide (digit z.1.2 (mirror m) = digit z.1.2 m ∧
      digit (getSide z .near) (mirror m) = digit (getSide z .near) m ∧
      digit (getSide z .far) (mirror m) = digit (getSide z .far) m ∧
      digit (getSide z .target) (mirror m) = digit (getSide z .target) m ∧
      digit (getSide z .sibling) (mirror m) = digit (getSide z .sibling) m)) = true := by
  decide +kernel

private theorem swapFive (u : Cut) (s : Kind → ℕ) (A B m : ℕ)
    (ha : A ∈ turns) (hb : B ∈ turns) (hm : m ∈ List.range 16) :
    five (1-A) (1-B) (mirror m) u.swap 255 s = five A B m u 255 s := by
  obtain ⟨x,y,_⟩ := of_decide_eq_true (List.all_eq_true.mp checkGate m hm)
  simp [turns] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [five,x,y] <;> ring

private theorem turn_sum (g : ℕ → ℤ) :
    (turns.map g).sum = (turns.map fun i => g (1-i)).sum := by
  simp [turns,add_comm]

private theorem mask_sum (g : ℕ → ℤ) :
    ((List.range 16).map g).sum = ((List.range 16).map fun i => g (mirror i)).sum := by
  change ([g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7,g 8,g 9,g 10,g 11,g 12,g 13,g 14,g 15]).sum =
    ([g 0,g 1,g 2,g 3,g 8,g 9,g 10,g 11,g 4,g 5,g 6,g 7,g 12,g 13,g 14,g 15]).sum
  simp only [List.sum_cons,List.sum_nil]
  ring

theorem guards_swap (u : Cut) (c h : ℕ) : guards u.swap c h = guards u c h := by
  rw [← fastGuardTable_eq]
  unfold fastGuardTable
  split
  · rfl
  apply congrArg (· * _)
  unfold fastSieve
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  apply congrArg (fun x : ℤ => (z.1.1 : ℤ) * x)
  rw [turn_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro A ha
  rw [turn_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro B hb
  rw [mask_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  obtain ⟨_,_,x⟩ := of_decide_eq_true (List.all_eq_true.mp checkGate m hm)
  obtain ⟨a,b,d,e,f⟩ := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp checkTable z hz) m hm)
  have side : (fun k => digit (getSide z k) (mirror m)) = fun k => digit (getSide z k) m := by
    funext k
    cases k <;> assumption
  rw [x,a,side,swapFive u _ A B m ha hb hm]

private theorem slot_swap (H : ℕ) (u : Cut) (g : Sym → Cut → ℕ → ℤ) :
    slot H u.swap g = slot H u (fun s v d => g s v.swap d) := by
  unfold slot
  rw [add_comm]
  rfl

private theorem run_swap (hs : List ℕ) (u : Cut) (g : Pattern → Cut → ℕ → ℤ) :
    runSlots hs u.swap g = runSlots hs u (fun p v d => g p v.swap d) := by
  induction hs generalizing u g with
  | nil => rfl
  | cons H hs ih => simp only [runSlots,slot_swap,ih]

theorem later_swap (u : Cut) (c h : ℕ) : later u.swap c h = later u c h := by
  unfold later block
  rw [run_swap]
  simp only [contract,guards_swap]

#print axioms later_swap
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
