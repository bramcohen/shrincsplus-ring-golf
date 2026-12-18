import Alias29ScanInput
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
abbrev Decision := Option (Word × BitVec 256)
def scan (q : Word → Query) (pick : BitVec 256 → Bool) :
    Nat → Word → OracleComp HashSpec Decision
  | 0,_ => pure none
  | n+1,i => hQuery (q i) >>= fun a =>
    if pick a then pure (some (i,a)) else scan q pick n (i+1)
def observe (t : MachineState) : Decision :=
  if t.pc = Sign.PC_hot_live then some (t.getReg .x18, raw t) else none

theorem unchanged {s t : MachineState} (hf : Frame s t) (hm : keepMsg t = keepMsg s)
    (hr : Ready s) (hh : Header s) :
    message t = message s ∧ picks t = picks s ∧ Header t := by
  obtain ⟨ht,ha⟩ := hf
  simp only [keepMsg,Prod.mk.injEq] at hm
  have h8 : t.getReg .x8 = s.getReg .x8 := by simp only [track,Prod.mk.injEq] at ht; tauto
  have h9 : t.getReg .x9 = s.getReg .x9 := by simp only [track,Prod.mk.injEq] at ht; tauto
  obtain ⟨h0,h3,h4,h5,h6,h7⟩ := hm
  refine ⟨?_,?_,h0.trans hh.1,h7.trans hh.2⟩
  · funext i
    unfold message
    congr 1
    funext j
    match j with
    | 0 => rfl
    | 1 => simp only [messageWords,h8]
    | 2 => simp only [messageWords,h8,h9]
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | j+7 => rfl
  · funext a
    exact Frame.gate ⟨ht,ha⟩ hr.2.1 hr.2.2.2.1 _ _ _ _

theorem success {s : MachineState} (hr : Ready s) (a : BitVec 256) :
    done (response s a) (next s a) := by
  unfold next
  rw [dif_pos hr]
  exact (((trial s hr).2.2.2.2.2 a).choose_spec.choose_spec.choose_spec).2.2.2.1

theorem same (n : Nat) (s : MachineState) (hr : Ready s) (hh : Header s)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    observe <$> loop n s = scan (message s) (picks s) n (s.getReg .x18) := by
  induction n generalizing s with
  | zero =>
    rw [loop,scan,map_pure]
    unfold observe
    rw [if_neg (by rw [hr.1];decide)]
  | succ n ih =>
    rw [loop,scan,map_bind,input s hh]
    refine bind_congr ?_
    intro a
    let t := next s a
    have d := success hr a
    obtain ⟨hj,hready⟩ := keep d
    have hm : t.mem = (response s a).mem := d.2.1
    have hlive : t.pc = Sign.PC_hot_live ↔ picks s a = true := live_iff s hr a
    change observe <$> (if t.pc = Sign.PC_hot_entry then loop n t else pure t) = _
    rcases d.2.2 with ⟨hp,hi,hl⟩|⟨hp,hi⟩|⟨hp,hi,hl⟩
    · change t.pc = _ at hp
      have hx : picks s a ≠ true := mt hlive.mpr (by rw [hp];decide)
      rw [if_pos hp,if_neg hx]
      have hf : Frame s t := by
        refine ⟨d.1,?_⟩
        intro x hx'
        change t.mem x = _
        rw [hm]
        exact (responseFrame s a).2 x hx'
      have hmsg : keepMsg t = keepMsg s := by
        unfold keepMsg MachineState.getMem
        rw [hm]
        exact keepMsg_response s a
      obtain ⟨hq,hpicks,hhead⟩ := unchanged hf hmsg hr hh
      change t.getReg .x18 = s.getReg .x18 + 1 at hi
      have htt : (t.getReg .x18).toNat+n = (t.getReg .x19).toNat := by
        rw [hi,BitVec.toNat_add,hj]
        have hs := (s.getReg .x19).isLt
        change ((s.getReg .x18).toNat + 1) % 2^64 + n = _
        rw [Nat.mod_eq_of_lt (show (s.getReg .x18).toNat+1 < 2^64 by omega)]
        omega
      rw [ih t (hready hp hr) hhead htt, hq,hpicks,hi]
    · change t.pc = _ at hp
      rw [if_neg (by rw [hp];decide),map_pure,if_pos (hlive.mp hp)]
      have hraw : raw t = a := by
        unfold raw MachineState.getMem
        rw [hm]
        exact raw_response s a
      unfold observe
      change t.getReg .x18 = s.getReg .x18 at hi
      rw [if_pos hp,hi,hraw]
    · change t.pc = _ at hp
      have hx : picks s a ≠ true := mt hlive.mpr (by rw [hp];decide)
      rw [if_neg (by rw [hp];decide),map_pure,if_neg hx]
      unfold observe
      rw [if_neg (by rw [hp];decide)]
      have nz : n = 0 := by
        change t.getReg .x18 = s.getReg .x18 + 1 at hi
        change t.getReg .x19 ≤ t.getReg .x18 at hl
        rw [hj,hi,BitVec.le_def,BitVec.toNat_add] at hl
        change (s.getReg .x19).toNat ≤ ((s.getReg .x18).toNat + 1) % 2^64 at hl
        have := hl.trans (Nat.mod_le ..)
        omega
      rw [nz,scan]

theorem scanner (n : Nat) (s : MachineState) (hr : Ready s) (hh : Header s) (pos : 0 < n)
    (he : (s.getReg .x18).toNat+n = (s.getReg .x19).toNat) :
    SimRun Sign.image s (scan (message s) (picks s) n (s.getReg .x18)) (119*n)
      (fun t o c => Settled n s t c ∧ o = observe t) := by
  rw [←same n s hr hh he]
  refine (SimRun.map observe (again n s hr pos he)).conseq le_rfl ?_
  rintro _ _ _ ⟨_,⟨rfl,h⟩,rfl⟩ _
  exact ⟨h,rfl⟩
#print axioms scanner
end
end Alias29.Images.Hot
