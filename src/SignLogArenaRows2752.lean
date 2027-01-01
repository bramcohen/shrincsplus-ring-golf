import SignLogArena2752
import SignLogTransport2752

/-! Check the loaded lower-tree row selectors of the failure-log image.
Each row has a two-instruction test and a three- or four-instruction body.
Use the capacity schedule that supplies the list arena bounds. -/

namespace Alias29.U2752.SignerLog.Arena
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose count w start pc atRow)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def window (l : Layer) := (image.code.drop (idx (start l))).take (LowerFrames.size l)
def part (l : Layer) (i n : Nat) := ((window l).drop i).take n

private theorem window_length (l : Layer) : (window l).length = LowerFrames.size l := by
  rw [window,List.length_take,List.length_drop,SignerLog.code_length]
  cases l <;> decide

theorem here (l : Layer) (i n : Nat) (fits : i+n ≤ LowerFrames.size l) :
    CodeAt image (pc l i) (part l i n) := by
  have h : CodeAt image (start l) (window l) := by
    apply CodeAt.of_take
    · cases l <;> decide
    · cases l <;> decide
    · rw [window_length]; cases l <;> decide
    · rw [window_length]; rfl
  exact CodeAt.sub h i n (by rw [window_length]; exact fits)

/-- Exclusive upper bound and length of the assignment ending in JAL. -/
private def rowsOf (l : Layer) : List (Nat × Nat) :=
  [(2,3),(4,4),(8,4),(16,3),(32,3),(64,3),(128,3)] ++
  match l with
  | .ht1 => [(248,3),(256,3),(496,3),(992,3),(1984,3)]
  | _ => [(256,3),(512,3),(1024,3)]

private def lookup (l : Layer) (j lo : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (upper,_)::xs => if j < upper then schedule l lo else lookup l j upper xs

private theorem lookup_eq (l : Layer) :
    ∀ j < count l, lookup l j 1 (rowsOf l) = schedule l j := by
  cases l <;> decide +kernel

private def test (l : Layer) (i n upper : Nat) : Result :=
  let bit := E.bin .sltu (.reg .x8) (.c (w upper))
  ⟨⟨{RegFile.init with r16 := bit},[],[]⟩,
    .ite .eq bit (.c 0) (.c (pc l (i+2+n))) (.c (pc l (i+2))),.branch,2,2⟩

private def assign (l : Layer) (n lo : Nat) : Result :=
  ⟨⟨{RegFile.init with r17 := .c (w (schedule l lo).1),r18 := .c (w (cap l lo))},[],[]⟩,
    .c (pc l (atRow l)),.jump,n,n⟩

private inductive Checked (l : Layer) : Nat → Nat → List (Nat × Nat) → Prop where
  | done : Checked l (atRow l) (count l) []
  | next {i lo n upper xs}
      (bounds : i+2+n ≤ LowerFrames.size l ∧ upper ≤ 1984 ∧ n ≤ 4)
      (branch : symRun {} (part l i 2) (pc l i) 2 = some (test l i n upper))
      (body : symRun {} (part l (i+2) n) (pc l (i+2)) n = some (assign l n lo))
      (tail : Checked l (i+2+n) upper xs) : Checked l i lo ((upper,n)::xs)

private theorem checked (l : Layer) : Checked l 11 1 (rowsOf l) := by
  cases l <;> simp only [rowsOf,List.cons_append,List.nil_append]
  all_goals
    repeat' refine Checked.next (by decide) rfl rfl ?_
    exact .done

variable {l : Layer} {i lo j : Nat} {xs : List (Nat × Nat)} {s : MachineState}

private theorem Checked.run (ok : Checked l i lo xs)
    (hp : s.pc = pc l i) (low : lo ≤ j) (high : j < count l) (ix : s.getReg .x8 = w j) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4 + 2 * xs.length ∧ t.pc = pc l (atRow l) ∧
      t.getReg .x17 = w (lookup l j lo xs).1 ∧ t.getReg .x18 = w (lookup l j lo xs).2 ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem := by
  induction ok generalizing s with
  | done => omega
  | @next i lo n upper xs bounds branch body _ ih =>
    have := LowerFrames.count_le l
    let u := (test l i n upper).toState s
    have first := symRun_sound branch (here l i 2 (by omega)) s hp True.intro
    have next : u.pc = if j < upper then pc l (i+2) else pc l (i+2+n) := by
      change (if ((if (s.getReg .x8).ult (w upper) then 1#64 else 0#64) == 0)
        then pc l (i+2+n) else pc l (i+2)) = _
      rw [ix,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      by_cases lt : j < upper <;> simp [lt]
    rw [lookup,List.length_cons]
    by_cases lt : j < upper
    · rw [if_pos lt] at next ⊢
      have last := symRun_sound body (here l _ _ bounds.1) u next True.intro
      refine ⟨_,2+n,first.trans last,by omega,rfl,rfl,rfl,?_,rfl⟩
      intro r hr
      cases r <;> first | rfl | exact absurd hr (by decide)
    · rw [if_neg lt] at next ⊢
      obtain ⟨t,k,run,bound,dest,m,c,keep,mem⟩ := ih (s := u) next (by omega) ix
      refine ⟨t,2+k,first.trans run,by omega,dest,m,c,?_,mem⟩
      intro r hr
      rw [keep r hr]
      cases r <;> first | rfl | exact absurd hr (by decide)

/-- No HASH is issued and the row selection touches no memory. -/
theorem select (hp : s.pc = pc l 11) (low : 1 ≤ j) (high : j < count l)
    (ix : s.getReg .x8 = w j) :
    ∃ t k, Steps image s k k t ∧ k ≤ choose l 24 28 24 ∧ t.pc = pc l (atRow l) ∧
      t.getReg .x17 = w (LowerFrames.modulus l j) ∧ t.getReg .x18 = w (cap l j) ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem := by
  have run := (checked l).run hp low high ix
  rw [lookup_eq l j high,modulus,
    show 4 + 2 * (rowsOf l).length = choose l 24 28 24 by cases l <;> rfl] at run
  exact run

#print axioms here
#print axioms select
end Alias29.U2752.SignerLog.Arena
