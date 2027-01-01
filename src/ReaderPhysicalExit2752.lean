import SignLogOwnerLayout2752
import SignLogOwnerJumpCode2752
import ReaderMeasureReturn2752

/-! First isolated exit uniqueness without a typed writer (`1.1.1.8.8.4.5`).
See Carbon3ReaderRisks23.md §1.2 and §3.1 Step 2.4. -/
namespace Uniform2752.Reader.Prep.Measure.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog (image sub sign_eq)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue
  (Prefix Endpoint observe ownerStop checked)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
  (log_layout branch_code miss_code tail_code dispatched)
open Alias29.U2752.Signer.Scan.OwnerPath (Height resume entry)
open Alias29.U2752.KeygenPath (selfRunUntil)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def TreeExit (s : MachineState) : Prop :=
  (∃ l : Height, s.pc = resume l) ∧ (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1)

def zeroExit (s : MachineState) (_ : ℕ) : Prop :=
  (∃ l : Height, s.pc = resume l) ∧ s.getReg .x10 = 0

theorem cut_eq_ownerStop : cut = ownerStop := rfl

theorem prefix_unique {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s t u : MachineState} {n : ℕ}
    (pt : Prefix im h stop s t n) (pu : Prefix im h stop s u n) : t = u := by
  have ht := congrArg Prod.fst (pt 0)
  have hu := congrArg Prod.fst (pu 0)
  rw [Nat.zero_add] at ht hu
  change (observe im h stop n s).1 = t at ht
  change (observe im h stop n s).1 = u at hu
  exact ht.symm.trans hu

theorem prefix_drop {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s t u : MachineState} {n m : ℕ} (hle : n ≤ m)
    (pt : Prefix im h stop s t n) (pu : Prefix im h stop s u m) :
    Prefix im h stop t u (m - n) := by
  intro k
  have h1 := pt (k + (m - n))
  have h2 := pu k
  rw [show k + (m - n) + n = k + m by omega] at h1
  have heq := h1.symm.trans h2
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  apply Prod.ext
  · exact hfst
  · dsimp only at hsnd ⊢
    omega

private theorem not_prefix_of_endpoint {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s u : MachineState} {k : ℕ} (done : Endpoint im stop s)
    (pre : Prefix im h stop s u (k + 1)) : False := by
  have hsnd := congrArg Prod.snd (pre 0)
  rw [Nat.zero_add, done.observe_eq] at hsnd
  dsimp only at hsnd
  omega

private theorem prefix_succ_step {im : Image} {h : Hash} {stop : MachineState → Prop}
    {s u : MachineState} {k : ℕ} (pre : Prefix im h stop s u (k + 1)) :
    ¬ stop s ∧
    ((fetch im s = some (.base .ECALL) ∧ s.getReg .x5 = 0 ∧ hashArgumentsValid s = true) ∨
     (∃ i w, fetch im s = some i ∧ i ≠ .base .ECALL ∧ ordinaryStep s i = some w ∧
        Prefix im h stop w u k)) := by
  have hsnd := congrArg Prod.snd (pre 0)
  rw [Nat.zero_add] at hsnd
  change (observe im h stop (k + 1) s).2 = k + 1 + 0 at hsnd
  unfold observe at hsnd
  rw [selfRunUntil] at hsnd
  by_cases hstop : stop s
  · rw [if_pos hstop] at hsnd
    change 0 = k + 1 + 0 at hsnd
    omega
  refine ⟨hstop, ?_⟩
  rw [if_neg hstop] at hsnd
  split at hsnd
  · change 0 = k + 1 + 0 at hsnd
    omega
  · next hf =>
    by_cases hc : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact Or.inl ⟨hf, hc.1, hc.2⟩
    · rw [if_neg hc] at hsnd
      change 0 = k + 1 + 0 at hsnd
      omega
  · next i _ hf =>
    split at hsnd
    · change 0 = k + 1 + 0 at hsnd
      omega
    · next w step =>
      have one : Prefix im h stop s w 1 := Prefix.ordinary hstop hf step
      exact Or.inr ⟨i, w, hf, ordinaryStep_ne_ecall step, step,
        prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) one pre⟩

private theorem checked_window_step {a n : ℕ}
    (check : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Checked a n)
    (log : CodeAt image (BitVec.ofNat 64 a)
      (Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.window a n))
    {s : MachineState} {i : Instruction}
    (align : a % 4 = 0) (lower : a ≤ s.pc.toNat) (upper : s.pc.toNat < a + 4 * n)
    (ok : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Here s)
    (op : fetch image s = some i) :
    i ≠ .base .ECALL ∧
    ∀ w, ordinaryStep s i = some w →
      Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Next w := by
  have aligned : s.pc.toNat % 4 = 0 := by
    unfold fetch at op
    split at op
    next h => exact h.2
    · contradiction
  let j := (s.pc.toNat - a) / 4
  have len : j < (Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.window a n).length := by
    rw [check.len]; unfold j; omega
  have eq : BitVec.ofNat 64 (a + 4 * j) = s.pc := by
    have addr : a + 4 * j = s.pc.toNat := by unfold j; omega
    apply BitVec.eq_of_toNat_eq
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.pc.isLt]
  have pc : s.pc = BitVec.ofNat 64 a + BitVec.ofNat 64 (4 * j) := by
    rw [← eq, BitVec.ofNat_add]
  have word :
      (Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.window a n)[j]? =
      some (Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.window a n)[j] :=
    List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at log j _ word s pc).symm.trans op
  have test :=
    Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.checkWords_at check.test word
  rw [Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.checkWord, dec, eq] at test
  cases e : classify i with
  | none => simp [e] at test
  | some m =>
    refine ⟨?_, ?_⟩
    · intro hi
      rw [hi] at e
      cases e
    · intro w step
      apply ok.next (m := m)
      · simpa [e] using test
      · rw [classify_sound e] at step
        exact step

private theorem here_step {s : MachineState} {i : Instruction}
    (ok : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Here s)
    (op : fetch image s = some i) :
    i ≠ .base .ECALL ∧
    ∀ w, ordinaryStep s i = some w →
      Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Next w := by
  rcases ok with main | aux
  · have orig : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Here s := Or.inl main
    simp only [Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.pathPC,
      decide_eq_true_eq] at main
    rcases main with a | a | a
    · exact checked_window_step
        Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.four
        log_layout.opening.h4 (by decide) a.1 a.2 orig op
    · exact checked_window_step
        Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.five
        log_layout.opening.h5 (by decide) a.1 a.2 orig op
    · exact checked_window_step
        Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.six
        log_layout.opening.h6 (by decide) a.1 a.2 orig op
  · have band : 0x151c ≤ s.pc.toNat ∧ s.pc.toNat < 0x1564 := of_decide_eq_true aux.1
    exact checked_window_step
      Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.helper
      log_layout.opening.div (by decide) band.1 band.2 (Or.inr aux) op

private theorem pack_safe_step {s : MachineState} {i : Instruction}
    (ok : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.Safe s)
    (op : fetch image s = some i) :
    i ≠ .base .ECALL ∧
    ∀ w, ordinaryStep s i = some w →
      Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.Safe w ∨ w.pc = 0x74ac := by
  obtain ⟨j, hj, pc, eq⟩ :=
    Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.index_of_fetch
      (of_decide_eq_true ok.pc) op
  have len : j < Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip.length := by
    rw [Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip_length]; exact hj
  have word :
      Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip[j]? =
      some Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip[j] :=
    List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at
    Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip_here j _ word s pc).symm.trans op
  have test := Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.checkWords_at
    Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.strip_ok word
  rw [Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack.checkWord, dec, eq] at test
  cases e : classify i with
  | none => simp [e] at test
  | some m =>
    refine ⟨?_, ?_⟩
    · intro hi
      rw [hi] at e
      cases e
    · intro w step
      apply ok.next (m := m)
      · simpa [e] using test
      · rw [classify_sound e] at step
        exact step

private def PostExit (s : MachineState) : Prop :=
  (∃ l : Height, (s.pc = resume l + 4 ∨ s.pc = resume l + 12) ∧
      (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1) ∧ s.getReg .x6 = 4) ∨
  (∃ l : Height, s.pc = resume l + 16) ∨
  Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Next s ∨
  s.pc = 0x74ac ∨ s.pc = 0x74b0 ∨ s.pc = 0x74b4 ∨ s.pc = 0x74b8 ∨
  (s.pc = 0x74bc ∧ s.getReg .x5 = 1) ∨
  s.pc = 0x8ce8

private theorem postExit_ne_resume {s : MachineState} (post : PostExit s) (l : Height) :
    s.pc ≠ resume l := by
  intro hpc
  rcases post with ⟨l', h1 | h1, _, _⟩ | ⟨l', h1⟩ | hnext | h1 | h1 | h1 | h1 | ⟨h1, _⟩ | h1
  · rw [hpc] at h1; cases l <;> cases l' <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> cases l' <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> cases l' <;> exact absurd h1 (by decide)
  · rcases hnext with (main | aux) | safe | h1
    · rw [hpc] at main; cases l <;> exact absurd main (by decide)
    · have hd := aux.1; rw [hpc] at hd; cases l <;> exact absurd hd (by decide)
    · have hp := safe.pc; rw [hpc] at hp; cases l <;> exact absurd hp (by decide)
    · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)
  · rw [hpc] at h1; cases l <;> exact absurd h1 (by decide)

private theorem treeExit_step {h : Hash} {t u : MachineState} {k : ℕ}
    (out : TreeExit t) (pre : Prefix image h ownerStop t u (k + 1)) :
    ∃ w, PostExit w ∧ Prefix image h ownerStop w u k := by
  obtain ⟨⟨l, hpc⟩, hx10⟩ := out
  have a := branch_code.test l
  let w := (t.setReg .x6 4).setPC (resume l + 4)
  have load : fetch image t = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch a t hpc).trans rfl
  have one : ordinaryStep t (.base (.ADDI .x6 .x0 4)) = some w := by
    change some ((t.setReg .x6 4).setPC (t.pc + 4)) = _
    rw [hpc]
  have go : ¬ ownerStop t := by unfold ownerStop; rw [hpc]; cases l <;> decide
  have step : Prefix image h ownerStop t w 1 := Prefix.ordinary go load one
  refine ⟨w, Or.inl ⟨l, Or.inl rfl, hx10, rfl⟩,
    prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) step pre⟩

private theorem postExit_step {h : Hash} {s u : MachineState} {k : ℕ}
    (post : PostExit s) (pre : Prefix image h ownerStop s u (k + 1)) :
    ∃ w, PostExit w ∧ Prefix image h ownerStop w u k := by
  rcases post with ⟨l, hpc | hpc, hx10, hx6⟩ | ⟨l, hpc⟩ | hnext |
      hpc | hpc | hpc | hpc | ⟨hpc, hx5⟩ | hpc
  · -- resume l + 4
    have a := branch_code.test l
    let w := s.setPC (resume l + 12)
    have test : fetch image s = some (.base (.BNE .x10 .x6 8)) :=
      (CodeAt.fetch_at a 1 _ rfl s hpc).trans rfl
    have one : ordinaryStep s (.base (.BNE .x10 .x6 8)) = some w := by
      rw [classify_sound (m := .branch .ne .x10 .x6 8) rfl, Micro.exec, hpc, hx6]
      rcases hx10 with hx10 | hx10 <;> rw [hx10] <;> cases l <;> rfl
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; cases l <;> decide
    exact ⟨w, Or.inl ⟨l, Or.inr rfl, hx10, hx6⟩,
      prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go test one) pre⟩
  · -- resume l + 12
    have b := branch_code.hit l
    have test : fetch image s = some (.base (.BNE .x10 .x0 8)) :=
      (CodeAt.fetch b s hpc).trans rfl
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; cases l <;> decide
    rcases hx10 with hx10 | hx10
    · let w := s.setPC (resume l + 16)
      have one : ordinaryStep s (.base (.BNE .x10 .x0 8)) = some w := by
        rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, hpc, hx10,
          show s.getReg .x0 = 0 from rfl]
        cases l <;> rfl
      exact ⟨w, Or.inr (Or.inl ⟨l, rfl⟩),
        prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go test one) pre⟩
    · let w := s.setPC (entry l)
      have one : ordinaryStep s (.base (.BNE .x10 .x0 8)) = some w := by
        rw [classify_sound (m := .branch .ne .x10 .x0 8) rfl, Micro.exec, hpc, hx10,
          show s.getReg .x0 = 0 from rfl]
        cases l <;> rfl
      have here : Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.Next w := by
        refine Or.inl (Or.inl ?_)
        change Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening.pathPC (entry l) = true
        cases l <;> decide
      exact ⟨w, Or.inr (Or.inr (Or.inl here)),
        prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go test one) pre⟩
  · -- resume l + 16
    obtain ⟨off, op, target⟩ := miss_code l
    let w := s.setPC 0x8ce8
    have one : ordinaryStep s (.base (.JAL .x0 off)) = some w := by
      change some (s.setPC (s.pc + signExtend21 off)) = _
      rw [hpc, target]
      rfl
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; cases l <;> decide
    exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))),
      prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go (op s hpc) one) pre⟩
  · -- Opening.Next s
    rcases hnext with ok | safe | hstop
    · obtain ⟨_, ⟨hf, _, _⟩ | ⟨i, w, hf, _, step, tail⟩⟩ := prefix_succ_step pre
      · exact absurd rfl (here_step ok hf).1
      · exact ⟨w, Or.inr (Or.inr (Or.inl ((here_step ok hf).2 w step))), tail⟩
    · obtain ⟨_, ⟨hf, _, _⟩ | ⟨i, w, hf, _, step, tail⟩⟩ := prefix_succ_step pre
      · exact absurd rfl (pack_safe_step safe hf).1
      · rcases (pack_safe_step safe hf).2 w step with safe' | h74ac
        · exact ⟨w, Or.inr (Or.inr (Or.inl (Or.inr (Or.inl safe')))), tail⟩
        · exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inl h74ac))), tail⟩
    · exact absurd pre (not_prefix_of_endpoint (Or.inl (Or.inr hstop)))
  · -- 0x74ac
    have one := checked (h := h) hpc
    by_cases hne : s.getReg .x10 ≠ 0
    · rw [if_pos hne] at one
      exact ⟨s.setPC 0x74b4,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) one pre⟩
    · rw [if_neg hne] at one
      exact ⟨s.setPC 0x74b0,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) one pre⟩
  · -- 0x74b0
    have op : fetch image s = some (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) :=
      (CodeAt.fetch_at tail_code 1 _ rfl s hpc).trans rfl
    have jump : ordinaryStep s (.base (.JAL .x0 (BitVec.ofInt 21 (-24900)))) =
        some (s.setPC 0x136c) := by
      change some (s.setPC (s.pc + signExtend21 (BitVec.ofInt 21 (-24900)))) = _
      rw [hpc, show (0x74b0 : Word) + signExtend21 (BitVec.ofInt 21 (-24900)) = 0x136c by
        decide +kernel]
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; decide
    exact ⟨s.setPC 0x136c, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr rfl)))),
      prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go op jump) pre⟩
  · -- 0x74b4
    have op : fetch image s = some (.base (.ADDI .x10 .x0 0)) :=
      (CodeAt.fetch_at tail_code 2 _ rfl s hpc).trans rfl
    have one : ordinaryStep s (.base (.ADDI .x10 .x0 0)) =
        some ((s.setReg .x10 0).setPC 0x74b8) := by
      change some ((s.setReg .x10 0).setPC (s.pc + 4)) = _
      rw [hpc]; rfl
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; decide
    exact ⟨(s.setReg .x10 0).setPC 0x74b8,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
      prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go op one) pre⟩
  · -- 0x74b8
    have op : fetch image s = some (.base (.ADDI .x5 .x0 1)) :=
      (CodeAt.fetch_at tail_code 3 _ rfl s hpc).trans rfl
    have one : ordinaryStep s (.base (.ADDI .x5 .x0 1)) =
        some ((s.setReg .x5 1).setPC 0x74bc) := by
      change some ((s.setReg .x5 1).setPC (s.pc + 4)) = _
      rw [hpc]; rfl
    have go : ¬ ownerStop s := by unfold ownerStop; rw [hpc]; decide
    exact ⟨(s.setReg .x5 1).setPC 0x74bc,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
      prefix_drop (Nat.succ_le_succ (Nat.zero_le k)) (Prefix.ordinary go op one) pre⟩
  · -- 0x74bc with x5 = 1
    have op : fetch image s = some (.base .ECALL) :=
      (CodeAt.fetch_at tail_code 4 _ rfl s hpc).trans rfl
    exact absurd pre (not_prefix_of_endpoint (Or.inr ⟨op, hx5⟩))
  · -- 0x8ce8
    exact absurd pre (not_prefix_of_endpoint (Or.inl (Or.inl hpc)))

private theorem postExit_preserved {h : Hash} :
    ∀ (k : ℕ) {s u : MachineState},
      PostExit s → Prefix image h ownerStop s u k → PostExit u
  | 0, s, u, post, pre => by
    have eq : s = u := prefix_unique Prefix.refl pre
    exact eq ▸ post
  | k + 1, s, u, post, pre => by
    obtain ⟨w, post', tail⟩ := postExit_step post pre
    exact postExit_preserved k post' tail

theorem noLaterExit {h : Hash} {s t u : MachineState} {n m : ℕ}
    (pre : Prefix (sub.image .sign) h cut s t n)
    (out : TreeExit t)
    (later : Prefix (sub.image .sign) h cut s u m)
    (lt : n < m) : ¬ ∃ l : Height, u.pc = resume l := by
  have tail : Prefix image h ownerStop t u ((m - n - 1) + 1) := by
    have h1 := prefix_drop (Nat.le_of_lt lt) pre later
    rwa [show m - n = (m - n - 1) + 1 by omega] at h1
  obtain ⟨w, post, rest⟩ := treeExit_step out tail
  have postU : PostExit u := postExit_preserved (m - n - 1) post rest
  rintro ⟨l, hpc⟩
  exact postExit_ne_resume postU l hpc

theorem exitUnique {h : Hash} {s t u : MachineState} {n m : ℕ}
    (preT : Prefix (sub.image .sign) h cut s t n) (outT : TreeExit t)
    (preU : Prefix (sub.image .sign) h cut s u m) (outU : TreeExit u) :
    n = m ∧ t = u := by
  have hnm : n = m := by
    rcases Nat.lt_trichotomy n m with hlt | heq | hgt
    · exact absurd outU.1 (noLaterExit preT outT preU hlt)
    · exact heq
    · exact absurd outT.1 (noLaterExit preU outU preT hgt)
  subst hnm
  exact ⟨rfl, prefix_unique preT preU⟩

theorem at_return {g : Hash} {s t : MachineState} {n : ℕ}
    (pre : Prefix (sub.image .sign) g cut s t n)
    (out : TreeExit t) :
    first zeroExit g s ↔ t.getReg .x10 = 1 := by
  constructor
  · rintro ⟨i, ⟨u, l, preU, hpc, hx10⟩, _⟩
    have ⟨_, htu⟩ := exitUnique pre out preU ⟨⟨l, hpc⟩, Or.inr hx10⟩
    rw [htu]
    exact hx10
  · intro hx10
    obtain ⟨⟨l, hpc⟩, _⟩ := out
    refine ⟨n, ⟨t, l, pre, hpc, hx10⟩, ?_⟩
    intro j hj
    refine ⟨?_, ?_⟩
    · rintro ⟨u, lu, preU, hpcU, hx10U⟩
      exact noLaterExit preU ⟨⟨lu, hpcU⟩, Or.inr hx10U⟩ pre hj ⟨l, hpc⟩
    · intro u _ preU hz
      exact noLaterExit preU ⟨hz.1, Or.inl hz.2⟩ pre hj ⟨l, hpc⟩

#print axioms cut_eq_ownerStop
#print axioms prefix_unique
#print axioms prefix_drop
#print axioms noLaterExit
#print axioms exitUnique
#print axioms at_return
end
end Uniform2752.Reader.Prep.Measure.Owner
