import SignLogMenuWindow2752

/-! Carry the state base, height and retry data across the existing
menu clear. Equal-length ordinary traces from the same state have a
unique endpoint, so the frame and the cleared flags hold together. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogMenu
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
open Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow (three jump)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000

variable {s t u : MachineState} {i n : Nat} {h : Height}

private theorem unique_end {k a b : Nat} (r : Steps image s k a t) (q : Steps image s k b u) :
    t = u := by
  induction r generalizing u b with
  | refl => cases q; rfl
  | @step s v t op k c f g _ ih =>
    cases q with
    | step fetch step tail =>
      rw [f] at fetch
      cases fetch
      rw [g] at step
      cases step
      exact ih tail

private theorem frame_loop (hash : Hash) (left : Nat) (lim : n ≤ 8192) (sum : i+left = n)
    (pc : s.pc = if i < n then 0x6d98 else 0x6da4)
    (cur : (s.getReg .x6).toNat = 0x80000 + 64*i)
    (bound : (s.getReg .x7).toNat = 0x80000 + 64*n) :
    ∃ t, Steps image s (3*left) (3*left) t ∧ Charge hash s t 0 (3*left) ∧ t.pc = 0x6da4 := by
  induction left generalizing s i with
  | zero =>
    exact ⟨_,.refl _,⟨fun _ ok => .next ok,0,.refl,le_rfl⟩,pc.trans (if_neg (by omega))⟩
  | succ left ih =>
    have code : CodeAt image 0x6d98 Menu.loopCode :=
      CodeAt.of_take (by decide) (by decide) (by decide) rfl
    have flag : (s.getReg .x6 + 56).toNat = 0x80000 + 64*i + 56 := by
      rw [BitVec.toNat_add,cur,show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt (by omega)]
    have ok : Menu.turn.res.obligs s := by
      change accessValid (s.getReg .x6 + 56) 8 = true
      apply accessValid_of_nat
      · rw [flag]; unfold MEMORY_BYTES; omega
      · rw [flag]; omega
    have r := symRun_sound Menu.turn code s (pc.trans (if_pos (by omega))) ok
    have next : (s.getReg .x6 + 64).toNat = 0x80000 + 64*(i+1) := by
      rw [BitVec.toNat_add,cur,show (64 : Word).toNat = 64 from rfl,Nat.mod_eq_of_lt (by omega)]
      omega
    have e : (Menu.turn.res.toState s).pc = if i+1 < n then 0x6d98 else 0x6da4 := by
      change (if (s.getReg .x6 + 64).ult (s.getReg .x7) then 0x6d98 else 0x6da4) = _
      simp only [BitVec.ult,decide_eq_true_eq,next,bound]
      split_ifs <;> first | rfl | omega
    obtain ⟨t,q,g,k⟩ := ih (i := i+1) (by omega) e next bound
    have cost := (three hash r (.inr (pc.trans (if_pos (by omega))))).trans g
    have eq : 3 + 3*left = 3*(left+1) := by omega
    rw [eq] at cost
    exact ⟨_,(r.trans q).of_eq eq eq,cost,k⟩

theorem clear (hash : Hash) (pc : s.pc = 0x6d8c) (pos : 0 < n) (lim : n ≤ 64)
    (count : (s.getReg .x26).toNat = n) :
    ∃ t, Charge hash s t 0 (4+384*n) ∧ t.pc = 0x7164 ∧
      t.getReg .x2 = s.getReg .x2 ∧ (∀ a, OutsideMenu a → t.getMem a = s.getMem a) ∧
      ∀ j, j < 128*n → t.getMem (Menu.flag j) = 0 := by
  obtain ⟨t,path,last,base,keep,flags⟩ := Owner.clear pc pos lim count
  have first : CodeAt image 0x6d8c Menu.setupCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have endAt : CodeAt image 0x6da4 Menu.endCode :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have r := symRun_sound Menu.setup first s pc True.intro
  have bound : ((Menu.setup.res.toState s).getReg .x7).toNat = 0x80000 + 64*(128*n) := by
    change ((s.getReg .x26 <<< (13 : Nat)) + 0x80000).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,count,
      show (0x80000 : Word).toNat = 0x80000 from rfl]
    omega
  obtain ⟨u,q,cost,p⟩ := frame_loop (s := Menu.setup.res.toState s) (i := 0) (n := 128*n)
    hash (128*n) (by omega) (by omega) (if_pos (by omega)).symm rfl bound
  have f := symRun_sound Menu.finish endAt u p True.intro
  have seq : Steps image s (3+3*(128*n)+1) (3+3*(128*n)+1) _ := (r.trans q).trans f
  have eq := unique_end path (seq.of_eq (by omega) rfl)
  refine ⟨t,?_,last,base,keep,flags⟩
  rw [eq]
  exact (((three hash r (.inl pc)).trans cost).trans (Alias29.U2752.SignerLog.Scan.TargetStages.MenuWindow.jump hash f p)).weaken (by omega)

#print axioms unique_end
#print axioms frame_loop
#print axioms clear
end Alias29.U2752.Signer.Scan.Stores.Owner.LogMenu
