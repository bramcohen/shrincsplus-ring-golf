import SignLogHeadEntry2752

/-!
Exact cost of a successful indexed append (rule 6 of
`docs/reduction/SignLogAtRequestTraversal2752.md`, "A budget at every lower search boundary").

`walk_exact` and `indexed_exact` restate `walk` and `indexed` with one more conclusion: when the
chain is accepted (every record differs and the length is below the counter), the step count is at
most `10·len + 3` for the walk and `10·len + 10` for the whole helper from 0x3c54, where `len` is the
chain length. The uniform bounds `10r` and `2567` stay for the terminal cases. The proofs are the
same inductions as in `SignLogHeadAppend2752` and `SignLogHeadEntry2752`. No hypotheses beyond
those of `walk` and `indexed`.
-/
namespace Alias29.U2752.LogHeads.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

variable {im : Image} {s t u : MachineState} {p q endSlot d : Word} {xs : List Word} {r : Nat}

theorem walk_exact (site : Site im) (chain : Chain s q xs endSlot) (cur : Cursor s q r)
    (lo : 0 < r) (hi : r ≤ 256) :
    ∃ t k, Steps im s k k t ∧ k ≤ 10*r ∧ (Accept s xs r → k ≤ 10 * xs.length + 3) ∧
      Outcome s t endSlot xs r := by
  induction xs generalizing s q r with
  | nil =>
    cases chain with
    | nil valid zero =>
      have ok : Accept s [] r := ⟨lo,by simp⟩
      refine ⟨_,3,insert site cur.1 (cur.2.2.1.trans zero) cur.2.1 valid,by omega,fun _ => by simp,
        fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩,fun bad => (bad ok).elim⟩
  | cons p xs ih =>
    cases r with
    | zero => omega
    | succ r =>
      cases chain with
      | cons valid read node tail =>
        obtain ⟨v,k,cmp,le,same,ptr,count,pos⟩ :=
          compare site cur.1 (cur.2.2.1.trans read) node
        by_cases diff : Different s p
        · rw [if_pos diff] at pos
          obtain ⟨w,sub,keep,ptr',count',nextPC⟩ :=
            debit (r := r) site pos (count.trans cur.2.2.2) (by omega)
          by_cases last : r = 0
          · rw [if_pos last] at nextPC
            have bad : ¬Accept s (p::xs) (r+1) := by
              intro ok
              have n := (accept_cons.mp ok).2.1
              omega
            obtain ⟨t,ret,out⟩ := stop site nextPC (same.trans keep) bad endSlot
            exact ⟨_,_,(cmp.trans sub).trans ret,by omega,fun ok => (bad ok).elim,out⟩
          rw [if_neg last] at nextPC
          obtain ⟨a,jump,fwd,cursor⟩ := follow site nextPC (ptr'.trans ptr) node count'
          have all := (same.trans keep).trans fwd
          obtain ⟨t,j,rest,cost,exact,out⟩ := ih (tail.keep all.mem) cursor (by omega) (by omega)
          have ok : Accept s (p::xs) (r+1) ↔ Accept a xs r := by
            rw [accept_cons,all.accept,and_iff_right diff]
          refine ⟨_,_,((cmp.trans sub).trans jump).trans rest,by omega,fun good => ?_,out.pre all ok⟩
          have := exact (ok.mp good)
          simp only [List.length_cons]
          omega
        · rw [if_neg diff] at pos
          have bad : ¬Accept s (p::xs) (r+1) := fun h => diff (accept_cons.mp h).1
          obtain ⟨t,ret,out⟩ := stop site pos same bad endSlot
          exact ⟨_,_,cmp.trans ret,by omega,fun ok => (bad ok).elim,out⟩


theorem indexed_exact (entry : Entry im) (site : Site im) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true) (near : parent s = s.getReg .x6)
    (chain : Chain s (bucket s) xs d) :
    ∃ t k, Steps im s k k t ∧ k ≤ 2567 ∧ (Accept (loaded s) xs 256 → k ≤ 10 * xs.length + 10) ∧
      Outcome (loaded s) t d xs 256 := by
  let a := (loaded s).setPC 0x3c64
  have branch : Steps im (loaded s) 1 1 a := by
    refine one (m := .branch .eq .x9 .x6 12) (CodeAt.fetch_at entry 1 _ rfl (loaded s) rfl) rfl rfl ?_
    change some ((loaded s).setPC (if parent s == s.getReg .x6 then 0x3c64 else 0x3c5c)) = _
    simp only [beq_iff_eq,if_pos near] <;> rfl
  let b := (a.setReg .x18 (pointer s (s.getReg .x4 + 8))).setPC 0x3c68
  have load : Steps im a 1 1 b := by
    refine one (m := .load .wu .x18 .x4 8) (CodeAt.fetch_at entry 4 _ rfl a rfl) rfl rfl ?_
    rw [Micro.exec,show a.getReg .x4 = s.getReg .x4 from rfl,LoadKind.width,if_pos limit]
    rfl
  let c := (b.setReg .x19 (s.getReg .x16 <<< (2 : Nat))).setPC 0x3c6c
  have shift : Steps im b 1 1 c :=
    one (m := .alu .x19 .sll (.reg .x16) (.imm 2)) (CodeAt.fetch_at entry 5 _ rfl b rfl) rfl rfl rfl
  let e := (c.setReg .x18 (bucket s)).setPC 0x3c70
  have add : Steps im c 1 1 e :=
    one (m := .alu .x18 .add (.reg .x18) (.reg .x19)) (CodeAt.fetch_at entry 6 _ rfl c rfl) rfl rfl rfl
  let f := (e.setReg .x17 256).setPC 0x3c74
  have init : Steps im e 1 1 f :=
    one (m := .alu .x17 .add (.reg .x0) (.imm 256)) (CodeAt.fetch_at entry 7 _ rfl e rfl) rfl rfl rfl
  let g := (f.setReg .x16 (pointer s (bucket s))).setPC 0x3c78
  have head : Steps im f 1 1 g := by
    refine one (m := .load .wu .x16 .x18 0#64) (CodeAt.fetch_at entry 8 _ rfl f rfl) rfl rfl ?_
    rw [Micro.exec,BitVec.add_zero,show f.getReg .x18 = bucket s from rfl,
      LoadKind.width,if_pos chain.validSlot]
    rfl
  have front : Steps im s 7 7 g :=
    ((((((readParent entry pc valid).trans branch).trans load).trans shift).trans add).trans init).trans head
  have same : Same (loaded s) g := by
    refine ⟨?_,rfl⟩
    intro x hx
    cases x <;> first | rfl | exact absurd hx (by unfold clobber; decide)
  obtain ⟨t,k,run,cost,exact,out⟩ := walk_exact site (chain.keep (t := g) rfl)
    (r := 256) ⟨rfl,rfl,rfl,rfl⟩ (by decide) (by decide)
  refine ⟨t,_,front.trans run,by omega,fun good => ?_,Outcome.pre same same.accept.symm out⟩
  have := exact (same.accept.mp good)
  omega

end Alias29.U2752.LogHeads.Append
