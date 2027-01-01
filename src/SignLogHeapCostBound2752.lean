import SignLogHeapSchedule2752
import SignLogHeapTraceBound2752
import SignLogHeapTwinAllowance2752
import SignLogHeapRootAllowance2752

/-!
The ledger of one search is bounded by a closed potential (`SignLogHeapBounded2752.md` §2–3,
the unrefined ledger form `u.L.steps + potential u.H ≤ L.steps + potential H + 58 + …`).

* `width s = s/2 + s%2`, `past s = (s/2) * ((s+1)/2)`; `past_succ`, `past_le`.
* `cIdx l H j`: the partner index read back from the CUR word of frame `j`.
* `Qpot l H = 4 * Σ_{2 ≤ j < count/2} (c_{2j}^2 − (past STEP_j + cIdx j))`: the row-scan allowance.
* `row_loops`: a row of frame `a` from partner index `c` books `4 k` loop steps and lowers
  `Qpot` by exactly `4 k` (`k` the scanned slots), given `STEP_a + 1 ≤ 2 c_{2a}`, `c ≤ width`
  and `cIdx = c`.
* `allowT_tipped`: a tip lowers `T` by `7 n` exactly like a match.
* `potential l H = 320 * freeSlots + Qpot + allowT (Ico 4 count) + allowD`.
* `chi`: the fixed-price phase potential (seek 18 or 76 with a saved cursor, row 58, match 18,
  resume 134, tip 0, a stop 18 at the root and 0 elsewhere), and
  `kappa l c = 294 * freeSlots − 76 * log2 active + chi + Qpot + allowT + allowD`.
* `cost_step`: under `Real` (phase realization and shape), a step books at most the drop of
  `kappa`, plus 2627 when it ends a search at a nonroot frame.
* `cost_le`: a search of `detPhases B offer` from the root seek `⟨H,.seek,L⟩` that stops first at
  `n` reaches `u` with
  `u.L.steps + potential l u.H ≤ L.steps + potential l H + 58 + (if u.H.active = 1 then 0 else
  12 * 320 + 2627)`.

No hypotheses beyond the realizations of the rules (`Real` carries the shape). Satisfiable as in
`SignLogHeapStepBound2752`.
-/

namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

variable {l : Layer} {I : Inputs} {H G : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}

def width (s : ℕ) : ℕ := s / 2 + s % 2
def past (s : ℕ) : ℕ := (s / 2) * ((s + 1) / 2)

theorem past_succ (s : ℕ) : past (s + 1) = past s + width s := by
  unfold past width
  rcases Nat.even_or_odd' s with ⟨k,rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h3 : 2 * k / 2 = k := by omega
    have h4 : 2 * k % 2 = 0 := by omega
    rw [h2,h1,h3,h4]; ring
  · have h1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h3 : (2 * k + 1) / 2 = k := by omega
    have h4 : (2 * k + 1) % 2 = 1 := by omega
    rw [h1,h2,h3,h4]; ring

theorem past_le {s m : ℕ} (h : s ≤ 2 * m) : past s ≤ m * m :=
  Nat.mul_le_mul (by omega) (by omega)

def cIdx (l : Layer) (H : Heap) (j : ℕ) : ℕ :=
  ((H.frame j).cur.toNat - (lists l (H.pa j)).toNat) / 32

def cellQ (l : Layer) (H : Heap) (j : ℕ) : ℕ :=
  capacity l (2 * j) * capacity l (2 * j) - (past (H.frame j).step + cIdx l H j)

def Qpot (l : Layer) (H : Heap) : ℕ := 4 * ∑ j ∈ Finset.Ico 2 (count l / 2), cellQ l H j

theorem cellQ_congr {j : ℕ} (e1 : (G.frame j).step = (H.frame j).step)
    (e2 : (G.frame j).cur = (H.frame j).cur) : cellQ l G j = cellQ l H j := by
  unfold cellQ cIdx Heap.pa; rw [e1,e2]

theorem Qpot_congr (e : ∀ j, 2 ≤ j → (G.frame j).step = (H.frame j).step ∧
    (G.frame j).cur = (H.frame j).cur) : Qpot l G = Qpot l H := by
  unfold Qpot
  congr 1
  apply Finset.sum_congr rfl
  intro j m
  have := (Finset.mem_Ico.1 m).1
  exact cellQ_congr (e j this).1 (e j this).2

theorem Qpot_update {a k : ℕ} (ha : 2 ≤ a) (hc : a < count l / 2)
    (other : ∀ j, j ≠ a → (G.frame j).step = (H.frame j).step ∧ (G.frame j).cur = (H.frame j).cur)
    (here : cellQ l G a + k = cellQ l H a) : Qpot l G + 4 * k = Qpot l H := by
  have mem : a ∈ Finset.Ico 2 (count l / 2) := Finset.mem_Ico.2 ⟨ha,hc⟩
  unfold Qpot
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
  have rest : ∑ j ∈ (Finset.Ico 2 (count l / 2)).erase a, cellQ l G j =
      ∑ j ∈ (Finset.Ico 2 (count l / 2)).erase a, cellQ l H j :=
    Finset.sum_congr rfl (fun j m => by
      have ne := Finset.ne_of_mem_erase m
      exact cellQ_congr (other j ne).1 (other j ne).2)
  rw [rest]
  omega

theorem cIdx_zero {j : ℕ} (e : (H.frame j).cur = 0) : cIdx l H j = 0 := by
  unfold cIdx; rw [e]; simp

theorem cIdx_rec {j c : ℕ} (ho : H.pa j < count l) (hc : c ≤ capacity l (H.pa j))
    (e : (H.frame j).cur = (recAddr l (H.pa j) c).truncate 32) : cIdx l H j = c := by
  have fit := lists_fit (l := l) ho
  have n := rec_toNat (l := l) ho hc
  unfold cIdx
  rw [e,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,n]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem restate_step_cur (G : Heap) (st : ℕ) (cu : BitVec 32) {j : ℕ} (ne : j ≠ G.active) :
    ((G.restate st cu).frame j).step = (G.frame j).step ∧
      ((G.restate st cu).frame j).cur = (G.frame j).cur := by
  rw [restate_frame,if_neg ne]; exact ⟨rfl,rfl⟩

/-- A row of frame `a` from partner index `c` pays its loop steps from `Qpot`. -/
theorem row_loops (G : Heap) (c : ℕ) (L : Ledger) (a2 : 2 ≤ G.active)
    (ac : G.active < count l / 2) (sl : G.top.step + 1 ≤ 2 * capacity l (2 * G.active))
    (cw : c ≤ width G.top.step) (ci : cIdx l G G.active = c) :
    Qpot l (rowNext l G c L).H + (rowNext l G c L).L.loops = Qpot l G + L.loops := by
  have c2 : count l / 2 * 2 ≤ count l := Nat.div_mul_le_self _ _
  have pl := past_le (s := G.top.step + 1) sl
  rw [past_succ] at pl
  have wm : width G.top.step ≤ capacity l (2 * G.active) := by unfold width; omega
  have q0 : cellQ l G G.active = capacity l (2 * G.active) * capacity l (2 * G.active) -
      (past G.top.step + c) := by
    unfold cellQ; rw [ci]; rfl
  unfold rowNext
  split
  · rename_i hn
    have hq := Qpot_update (l := l) (G := G.advanced) (H := G) (k := width G.top.step - c) a2 ac
      (fun j ne => restate_step_cur G _ _ ne) (by
        have s1 : (G.advanced.frame G.active).step = G.top.step + 1 := by
          rw [Heap.advanced,restate_frame,if_pos rfl]
        have s2 : (G.advanced.frame G.active).cur = 0 := by
          rw [Heap.advanced,restate_frame,if_pos rfl]
        have z := cIdx_zero (l := l) s2
        rw [q0]
        unfold cellQ
        rw [s1,z,past_succ]
        omega)
    show Qpot l G.advanced + (L.loops + 4 * (G.rowEnd - c)) = Qpot l G + L.loops
    have : G.rowEnd = width G.top.step := rfl
    rw [this]
    omega
  · rename_i i hi
    have hb := ((firstHit_some _ _ _).1 hi).1
    have re : G.rowEnd = width G.top.step := rfl
    rw [re] at hb
    have ot : G.other = G.pa G.active := rfl
    have tc := Schedule.twin_cap l G.active
    have oc' : capacity l G.other = capacity l (2 * G.active) := by
      have : G.other = 2 * G.active ∨ G.other = 2 * G.active + 1 := by unfold Heap.other; omega
      rcases this with e | e <;> rw [e]; rw [← tc]
    have olt : G.other < count l := by unfold Heap.other; omega
    have hq := Qpot_update (l := l)
      (G := G.cursored ((recAddr l G.other (c + i + 1)).truncate 32)) (H := G) (k := i + 1) a2 ac
      (fun j ne => restate_step_cur G _ _ ne) (by
        have s1 : ((G.cursored ((recAddr l G.other (c + i + 1)).truncate 32)).frame G.active).step =
            G.top.step := by rw [Heap.cursored,restate_frame,if_pos rfl]
        have s2 : ((G.cursored ((recAddr l G.other (c + i + 1)).truncate 32)).frame G.active).cur =
            (recAddr l G.other (c + i + 1)).truncate 32 := by
          rw [Heap.cursored,restate_frame,if_pos rfl]
        have pe : (G.cursored ((recAddr l G.other (c + i + 1)).truncate 32)).pa G.active =
            G.other := by unfold Heap.pa; rw [s1]; rfl
        have z : cIdx l (G.cursored ((recAddr l G.other (c + i + 1)).truncate 32)) G.active =
            c + i + 1 :=
          cIdx_rec (by rw [pe]; exact olt) (by rw [pe,oc']; omega) (by rw [s2,pe])
        rw [q0]
        unfold cellQ
        rw [s1,z]
        omega)
    show Qpot l (G.cursored _) + (L.loops + 4 * (i + 1)) = Qpot l G + L.loops
    omega

theorem tipped_frame_other {v : BitVec 256} {tw : Option ℕ} {j : ℕ} (ne : j ≠ H.active) :
    (H.tipped l v tw).frame j = H.frame j := by
  simp only [Heap.tipped,Function.update_apply,if_neg ne]

theorem tipped_frame_self {v : BitVec 256} {tw : Option ℕ} :
    (H.tipped l v tw).frame H.active = tipFrame l H v tw := by
  simp [Heap.tipped]

theorem allowT_tipped (F : Finset ℕ) (mem : H.active ∈ F) {v : BitVec 256} {tw : Option ℕ}
    (room : H.top.recs.length < capacity l H.active) :
    allowT l (H.tipped l v tw) F + 7 * H.top.recs.length = allowT l H F := by
  unfold allowT
  rw [← Finset.add_sum_erase _ _ mem,← Finset.add_sum_erase _ _ mem]
  have rest : ∑ j ∈ F.erase H.active, frameT l (H.tipped l v tw) j =
      ∑ j ∈ F.erase H.active, frameT l H j := by
    apply Finset.sum_congr rfl
    intro j hj
    unfold frameT
    rw [tipped_frame_other (Finset.ne_of_mem_erase hj)]
  rw [rest]
  unfold frameT
  rw [tipped_frame_self,tipFrame_length]
  have top : H.top = H.frame H.active := rfl
  rw [← top]
  have s := tri_succ H.top.recs.length
  have m := tri_mono (show H.top.recs.length + 1 ≤ capacity l H.active by omega)
  omega

theorem allowT_congr (F : Finset ℕ)
    (e : ∀ j ∈ F, (G.frame j).recs.length = (H.frame j).recs.length) : allowT l G F = allowT l H F :=
  Finset.sum_congr rfl (fun j m => by unfold frameT; rw [e j m])

theorem allowD_congr (e2 : (G.frame 2).recs = (H.frame 2).recs)
    (e3 : (G.frame 3).recs = (H.frame 3).recs) : allowD l G = allowD l H := by
  unfold allowD childFree childAllow bucketLen tagIdx
  rw [e2,e3]

/-- The full potential of the note: free slots, row scans, twin loops, root comparisons. -/
def potential (l : Layer) (H : Heap) : ℕ :=
  320 * freeSlots l H + Qpot l H + allowT l H (Finset.Ico 4 (count l)) + allowD l H

/-- The loop part. -/
def loopPot (l : Layer) (H : Heap) : ℕ :=
  Qpot l H + allowT l H (Finset.Ico 4 (count l)) + allowD l H

def chi (c : Config) : ℤ :=
  match c.phase with
  | .seek => if c.H.top.cur ≠ 0 then 76 else 18
  | .tip => 0
  | .row => 58
  | .matched _ _ => 18
  | .resume _ => 134
  | .stopped => if c.H.active = 1 then 18 else 0

def kappa (l : Layer) (c : Config) : ℤ :=
  294 * (freeSlots l c.H : ℤ) - 76 * (Nat.log 2 c.H.active : ℤ) + chi c + (loopPot l c.H : ℤ)

/-- The heap pieces a step keeps when it keeps every record list, STEP and CUR. -/
theorem loopPot_same (e : ∀ j, G.frame j = H.frame j) : loopPot l G = loopPot l H := by
  have Q : Qpot l G = Qpot l H := Qpot_congr (fun j _ => by rw [e j]; exact ⟨rfl,rfl⟩)
  have T : allowT l G (Finset.Ico 4 (count l)) = allowT l H (Finset.Ico 4 (count l)) :=
    allowT_congr _ (fun j _ => by rw [e j])
  have D : allowD l G = allowD l H := allowD_congr (by rw [e 2]) (by rw [e 3])
  unfold loopPot; rw [Q,T,D]

/-- A row on `G` (root or not) keeps `T`, `D` and the free slots, and lands at a phase with
`chi ≤ 18`, at the root a stop with `chi = 18`. -/
theorem restate_T_D (G : Heap) (st : ℕ) (cu : BitVec 32) :
    allowT l (G.restate st cu) (Finset.Ico 4 (count l)) = allowT l G (Finset.Ico 4 (count l)) ∧
      allowD l (G.restate st cu) = allowD l G :=
  ⟨allowT_congr _ (fun j _ => by rw [restate_recs]),
    allowD_congr (restate_recs G st cu 2) (restate_recs G st cu 3)⟩

theorem rowNext_chi (G : Heap) (c : ℕ) : chi (rowNext l G c L) ≤ 18 := by
  unfold rowNext
  split
  · show (if (G.advanced).top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 18
    rw [Heap.advanced,restate_cur,if_neg (by simp)]
  · show (18 : ℤ) ≤ 18; rfl

theorem rootNext_chi (G : Heap) : chi (rootNext l G L) ≤ 18 := by
  unfold rootNext
  split
  · show (if (G.advanced).top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 18
    rw [Heap.advanced,restate_cur,if_neg (by simp)]
  · show (if (G.cursored _).active = 1 then (18 : ℤ) else 0) ≤ 18
    split_ifs <;> omega

theorem rootNext_loops (G : Heap) (one : G.active = 1) :
    loopPot l (rootNext l G L).H + (rootNext l G L).L.loops = loopPot l G + L.loops ∧
      (rootNext l G L).L.steps = L.steps + 40 := by
  have Qe : ∀ st cu, Qpot l (G.restate st cu) = Qpot l G := fun st cu =>
    Qpot_congr (fun j j2 => restate_step_cur G st cu (by omega))
  unfold rootNext
  split
  · refine ⟨?_,?_⟩
    · show loopPot l G.advanced + (L.loops + 4 * 0) = loopPot l G + L.loops
      unfold loopPot Heap.advanced
      rw [Qe,(restate_T_D G _ _).1,(restate_T_D G _ _).2]; omega
    · show (L.add (rowBook 0)).steps = _
      rw [Ledger.steps_add]; rfl
  · refine ⟨?_,?_⟩
    · show loopPot l (G.cursored _) + (L.loops + 4 * 0) = loopPot l G + L.loops
      unfold loopPot Heap.cursored
      rw [Qe,(restate_T_D G _ _).1,(restate_T_D G _ _).2]; omega
    · show (L.add (rowBook 0)).steps = _
      rw [Ledger.steps_add]; rfl

theorem rowNext_steps (G : Heap) (c : ℕ) :
    (rowNext l G c L).L.steps = L.steps + 40 + ((rowNext l G c L).L.loops - L.loops) ∧
      L.loops ≤ (rowNext l G c L).L.loops := by
  unfold rowNext
  split
  · show (L.add (rowBook _)).steps = _ ∧ L.loops ≤ (L.add (rowBook _)).loops
    rw [Ledger.steps_add]
    simp only [rowBook,Ledger.steps,fixedCost,Ledger.add]
    omega
  · show (L.add (rowBook _)).steps = _ ∧ L.loops ≤ (L.add (rowBook _)).loops
    rw [Ledger.steps_add]
    simp only [rowBook,Ledger.steps,fixedCost,Ledger.add]
    omega

theorem rowNext_TD (G : Heap) (c : ℕ) :
    allowT l (rowNext l G c L).H (Finset.Ico 4 (count l)) = allowT l G (Finset.Ico 4 (count l)) ∧
      allowD l (rowNext l G c L).H = allowD l G ∧
      freeSlots l (rowNext l G c L).H = freeSlots l G ∧ (rowNext l G c L).H.active = G.active := by
  unfold rowNext
  split
  · exact ⟨(restate_T_D G _ _).1,(restate_T_D G _ _).2,freeSlots_restate _ _ _,rfl⟩
  · exact ⟨(restate_T_D G _ _).1,(restate_T_D G _ _).2,freeSlots_restate _ _ _,rfl⟩

theorem label_lt {H : Heap} (one : H.active = 2 ∨ H.active = 3) (v : BitVec 256) :
    H.label l v < 128 := by
  have m := modulus_root l
  have e : H.active / 2 = 1 := by omega
  unfold Heap.label
  rw [e]
  have := Nat.mod_lt (v.toNat % 2 ^ 120) m.1
  omega

noncomputable section
local instance costPhaseEq : DecidableEq Phase := Classical.typeDecidableEq _

theorem cost_step {c : Config} (r : Real l I Offer Inv c s) (go : c.phase ≠ .stopped) :
    (succ l I h c).L.steps + kappa l (succ l I h c) ≤
      c.L.steps + kappa l c +
        (if (succ l I h c).phase = .stopped ∧ (succ l I h c).H.active ≠ 1 then 2627 else 0) := by
  obtain ⟨pr,_,sh⟩ := r
  obtain ⟨H,ph,L⟩ := c
  have c8 : 8 ≤ count l := by cases l <;> decide
  have c4 := count_four l
  have c2 : count l / 2 * 2 ≤ count l := Nat.div_mul_le_self _ _
  cases ph with
  | seek =>
    have a : AtSeek l I H s := pr
    have ch0 : chi ⟨H,.seek,L⟩ = if H.top.cur ≠ 0 then 76 else 18 := rfl
    show (seekNext l H L).L.steps + kappa l (seekNext l H L) ≤ L.steps + kappa l ⟨H,.seek,L⟩ +
      (if (seekNext l H L).phase = .stopped ∧ (seekNext l H L).H.active ≠ 1 then 2627 else 0)
    have hs : (L.add head).steps = L.steps + 18 := by rw [Ledger.steps_add]; rfl
    unfold seekNext kappa
    split
    · rename_i e
      have n1 : H.active ≠ 1 := by intro o; unfold seekCase at e; rw [if_pos o] at e; split_ifs at e <;> cases e
      dsimp only
      have : chi ⟨H,.stopped,L.add head⟩ = 0 := by
        show (if H.active = 1 then (18 : ℤ) else 0) = 0; rw [if_neg n1]
      rw [hs,this,ch0]
      split_ifs <;> push_cast <;> omega
    · rename_i e
      have : chi ⟨H,.tip,L.add head⟩ = 0 := rfl
      dsimp only
      rw [hs,this,ch0]
      split_ifs <;> push_cast <;> omega
    · rename_i e
      have cu : H.top.cur ≠ 0 := by
        unfold seekCase at e; split_ifs at e <;> first | assumption | cases e
      have : chi ⟨H,.row,L.add head⟩ = 58 := rfl
      dsimp only
      rw [hs,this,ch0,if_pos cu]
      split_ifs <;> push_cast <;> omega
    · rename_i e
      have cu : H.top.cur = 0 := by
        unfold seekCase at e; split_ifs at e <;> first | (exact of_not_not (by assumption)) | cases e
      have c1 : chi ⟨H.descend,.seek,L.add head⟩ ≤ 76 := by
        show (if H.descend.top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 76; split_ifs <;> omega
      have fs : freeSlots l H.descend = freeSlots l H := rfl
      have lp : loopPot l H.descend = loopPot l H := loopPot_same (fun _ => rfl)
      have lg : Nat.log 2 H.descend.active = Nat.log 2 H.active + 1 := by
        show Nat.log 2 (2 * H.active + H.top.step % 2) = _
        exact log_double a.active.1 (Nat.mod_lt _ (by decide))
      dsimp only
      rw [hs,fs,lp,lg,ch0,if_neg (by simpa using cu)]
      split_ifs <;> push_cast <;> omega
  | tip =>
    have ta := TipAt.of_case pr.1 pr.2.1 pr.2.2
    have act := pr.1.active
    have c2' : 4 ≤ H.active := by have tip : count l / 2 ≤ H.active := ta.tip; omega
    have mem : H.active ∈ Finset.Ico 4 (count l) := Finset.mem_Ico.2 ⟨c2',act.2⟩
    set v := tipAnswerH l I h H
    set tw := firstTwin H.top.recs (v.extractLsb' 0 64)
      (Signer.Scan.Attached.Route.LowerCall.Tip.high l v)
    have fs := freeSlots_insert (l := l) (H := H) (H' := H.tipped l v tw) (by omega) act.2 ta.room
      (fun j e => by rw [tipped_frame_other e])
      (by rw [tipped_frame_self]; exact tipFrame_length H _ _)
    have T := allowT_tipped (l := l) (H := H) (v := v) (tw := tw) _ mem ta.room
    have D : allowD l (H.tipped l v tw) = allowD l H :=
      allowD_congr (by rw [tipped_frame_other (by omega)]) (by rw [tipped_frame_other (by omega)])
    have Q : Qpot l (H.tipped l v tw) = Qpot l H := Qpot_congr (fun j _ => by
      by_cases e : j = H.active
      · subst e; rw [tipped_frame_self]; exact ⟨rfl,rfl⟩
      · rw [tipped_frame_other e]; exact ⟨rfl,rfl⟩)
    show ((L.add (body (7 * H.top.recs.length))).steps : ℤ) +
        kappa l ⟨H.tipped l v tw,.resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩ ≤
      L.steps + kappa l ⟨H,.tip,L⟩ + (if Phase.resume H.top.recs.length = .stopped ∧ (H.tipped l v tw).active ≠ 1 then 2627 else 0)
    have hs : (L.add (body (7 * H.top.recs.length))).steps = L.steps + 160 + 7 * H.top.recs.length := by
      rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; ring
    unfold kappa loopPot
    dsimp only
    have ae : (H.tipped l v tw).active = H.active := rfl
    have c134 : chi ⟨H.tipped l v tw,.resume H.top.recs.length,L.add (body (7 * H.top.recs.length))⟩
      = 134 := rfl
    have c0 : chi ⟨H,.tip,L⟩ = 0 := rfl
    rw [hs,ae,c134,c0,Q,D,if_neg (by simp)]
    push_cast
    omega
  | row =>
    have hr : Here l I H s := pr.1
    have cr : seekCase l H = .row := pr.2.2.1
    have shp : Shape l H none := sh
    have cu : H.top.cur ≠ 0 := by
      unfold seekCase at cr; split_ifs at cr <;> first | assumption | cases cr
    show (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).L.steps +
        kappa l (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L) ≤
      L.steps + kappa l ⟨H,.row,L⟩ +
        (if (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).phase = .stopped ∧
          (if 2 ≤ H.active then rowNext l H (H.curIdx l) L else rootNext l H L).H.active ≠ 1
          then 2627 else 0)
    have c58 : chi ⟨H,.row,L⟩ = 58 := rfl
    split
    · rename_i a2
      have ac : H.active < count l / 2 := by
        unfold seekCase at cr
        split_ifs at cr with h1 h2 h3 <;> first | omega | cases cr
      obtain ⟨c,c1,cw,ce⟩ := shp.cursor H.active a2 ac cu
      have ot : H.other = H.pa H.active := rfl
      have tc := Schedule.twin_cap l H.active
      have olt : H.pa H.active < count l := by unfold Heap.pa; omega
      have ocap : capacity l (H.pa H.active) = capacity l (2 * H.active) := by
        have : H.pa H.active = 2 * H.active ∨ H.pa H.active = 2 * H.active + 1 := by
          unfold Heap.pa; omega
        rcases this with e | e <;> rw [e]; rw [← tc]
      have wm : width H.top.step ≤ capacity l (2 * H.active) := by
        have p := shp.partner H.active (by omega) ac
        have rm := hr.real.room (H.pa H.active) (by unfold Heap.pa; omega) olt
        unfold width; rw [← ocap]; have : H.top = H.frame H.active := rfl; rw [this]; omega
      change c ≤ width H.top.step at cw
      have ci : cIdx l H H.active = c := cIdx_rec olt (by rw [ocap]; exact cw.trans wm) ce
      have idx : H.curIdx l = c := ci
      have sl : H.top.step + 1 ≤ 2 * capacity l (2 * H.active) := by
        have d := shp.drawn H.active (by omega) ac
        rw [if_pos ((made_none H H.active).2 cu)] at d
        have dlt : H.dr H.active < count l := by unfold Heap.dr; omega
        have rm := hr.real.room (H.dr H.active) (by unfold Heap.dr; omega) dlt
        have dcap : capacity l (H.dr H.active) = capacity l (2 * H.active) := by
          have : H.dr H.active = 2 * H.active ∨ H.dr H.active = 2 * H.active + 1 := by
            unfold Heap.dr; omega
          rcases this with e | e <;> rw [e]; rw [← tc]
        have : H.top = H.frame H.active := rfl
        rw [this]; omega
      rw [idx]
      have RL := row_loops (l := l) H c L a2 ac sl cw ci
      obtain ⟨st,le⟩ := rowNext_steps (l := l) (L := L) H c
      obtain ⟨T,D,F,A⟩ := rowNext_TD (l := l) (L := L) H c
      have chn := rowNext_chi (l := l) (L := L) H c
      unfold kappa loopPot
      dsimp only
      rw [st,T,D,F,A,c58]
      split_ifs <;> push_cast <;> omega
    · rename_i n2
      have one : H.active = 1 := by have := hr.active.1; omega
      obtain ⟨lp,st⟩ := rootNext_loops (l := l) (L := L) H one
      have chn := rootNext_chi (l := l) (L := L) H
      have F : freeSlots l (rootNext l H L).H = freeSlots l H := (rootNext_shape (l := l) (L := L) H).2.1
      have A : (rootNext l H L).H.active = H.active := (rootNext_shape (l := l) (L := L) H).1
      have lo : L.loops ≤ (rootNext l H L).L.loops := by
        unfold rootNext; split <;> (show L.loops ≤ L.loops + 4 * 0; omega)
      unfold kappa
      dsimp only
      rw [st,F,A,c58]
      split_ifs <;> push_cast <;> omega
  | matched li ri =>
    have a : MatchAt l I H s li ri := pr
    have act := a.here.active
    have c18 : chi ⟨H,.matched li ri,L⟩ = 18 := rfl
    show (matchedNext l I h H li ri L).L.steps + kappa l (matchedNext l I h H li ri L) ≤
      L.steps + kappa l ⟨H,.matched li ri,L⟩ +
        (if (matchedNext l I h H li ri L).phase = .stopped ∧
          (matchedNext l I h H li ri L).H.active ≠ 1 then 2627 else 0)
    unfold matchedNext
    set v := h (pairQuery l I H li ri)
    split
    · rename_i d4
      set tw := firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v)
      have mem : H.active ∈ Finset.Ico 4 (count l) := Finset.mem_Ico.2 ⟨d4,act.2⟩
      have fs := freeSlots_insert (l := l) (H' := H.matched l li ri v tw) a.deep act.2 a.room
        (fun j e => by rw [matched_frame_other e])
        (by rw [matched_frame_self]; exact matchedFrame_length l H _ _ _ _)
      have T := allowT_matched (l := l) (H := H) (li := li) (ri := ri) (v := v) (tw := tw) _ mem a.room
      have D : allowD l (H.matched l li ri v tw) = allowD l H :=
        allowD_congr (by rw [matched_frame_other (by omega)]) (by rw [matched_frame_other (by omega)])
      have Q : Qpot l (H.matched l li ri v tw) = Qpot l H := Qpot_congr (fun j _ => by
        by_cases e : j = H.active
        · subst e; rw [matched_frame_self]; exact ⟨rfl,rfl⟩
        · rw [matched_frame_other e]; exact ⟨rfl,rfl⟩)
      have hs : (L.add (body (7 * H.top.recs.length))).steps =
          L.steps + 160 + 7 * H.top.recs.length := by
        rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost]; ring
      show ((L.add (body (7 * H.top.recs.length))).steps : ℤ) +
          kappa l ⟨H.matched l li ri v tw,.resume H.top.recs.length,
            L.add (body (7 * H.top.recs.length))⟩ ≤ _ + _ + (if Phase.resume H.top.recs.length = .stopped ∧ (H.matched l li ri v tw).active ≠ 1 then 2627 else 0)
      unfold kappa loopPot
      dsimp only
      have ae : (H.matched l li ri v tw).active = H.active := rfl
      have c134 : chi ⟨H.matched l li ri v tw,.resume H.top.recs.length,
        L.add (body (7 * H.top.recs.length))⟩ = 134 := rfl
      rw [hs,ae,c134,c18,Q,D,if_neg (by simp)]
      push_cast
      omega
    · rename_i d4
      split
      · rename_i fr
        have one : H.active = 2 ∨ H.active = 3 := by have := a.deep; omega
        have lab := label_lt (l := l) one v
        have D := allowD_appended (l := l) (li := li) (ri := ri) one a.room lab fr.1
        have fs := freeSlots_insert (l := l) (H' := H.appended l li ri v) a.deep act.2 a.room
          (fun j e => by rw [appended_frame_other H e])
          (by rw [appended_frame_self,appended_len]; rfl)
        have T : allowT l (H.appended l li ri v) (Finset.Ico 4 (count l)) =
            allowT l H (Finset.Ico 4 (count l)) :=
          allowT_congr _ (fun j m => by
            have := (Finset.mem_Ico.1 m).1
            rw [appended_frame_other H (by omega)])
        have Q : Qpot l (H.appended l li ri v) = Qpot l H := Qpot_congr (fun j _ => by
          by_cases e : j = H.active
          · subst e; rw [appended_frame_self]; exact ⟨rfl,rfl⟩
          · rw [appended_frame_other H e]; exact ⟨rfl,rfl⟩)
        have hs : (L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))).steps =
            L.steps + 160 + (10 * bucketLen H H.active (H.label l v) + 5) := by
          rw [Ledger.steps_add]; simp only [body,Ledger.steps,fixedCost,bucketLen]; ring_nf; rfl
        show ((L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))).steps : ℤ) +
            kappa l ⟨H.appended l li ri v,.resume H.top.recs.length,
              L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))⟩ ≤ _ + _ +
            (if Phase.resume H.top.recs.length = .stopped ∧ (H.appended l li ri v).active ≠ 1 then 2627 else 0)
        unfold kappa loopPot
        dsimp only
        have ae : (H.appended l li ri v).active = H.active := rfl
        have c134 : chi ⟨H.appended l li ri v,.resume H.top.recs.length,
          L.add (body (10 * (tagIdx H.top (H.label l v)).length + 5))⟩ = 134 := rfl
        rw [hs,ae,c134,c18,Q,T,if_neg (by simp)]
        push_cast
        omega
      · have n1 : H.active ≠ 1 := by have := a.deep; omega
        have hs : (L.add (loopsOnly 2627)).steps = L.steps + 2627 := by
          rw [Ledger.steps_add]; rfl
        show ((L.add (loopsOnly 2627)).steps : ℤ) + kappa l ⟨H,.stopped,L.add (loopsOnly 2627)⟩ ≤
          _ + _ + (if (Phase.stopped = .stopped ∧ H.active ≠ 1) then 2627 else 0)
        have c0 : chi ⟨H,.stopped,L.add (loopsOnly 2627)⟩ = 0 := by
          show (if H.active = 1 then (18 : ℤ) else 0) = 0; rw [if_neg n1]
        unfold kappa
        dsimp only
        rw [hs,c0,c18,if_pos ⟨rfl,n1⟩]
        push_cast
        omega
  | resume n =>
    have a : AtResume l I H s n := pr
    have shp : Shape l H (some n) := sh
    have lg := log_half a.active.1
    have c134 : chi ⟨H,.resume n,L⟩ = 134 := rfl
    have fp : freeSlots l H.popped = freeSlots l H := rfl
    have lpp : loopPot l H.popped = loopPot l H := loopPot_same (fun _ => rfl)
    have ap : H.popped.active = H.active / 2 := rfl
    show (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).L.steps +
        kappa l (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L) ≤
      L.steps + kappa l ⟨H,.resume n,L⟩ +
        (if (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).phase = .stopped ∧
          (if 4 ≤ H.active then rowNext l H.popped 0 L else rootNext l H.popped L).H.active ≠ 1
          then 2627 else 0)
    have lgz : (Nat.log 2 H.active : ℤ) = Nat.log 2 (H.active / 2) + 1 := by
      rw [← lg]; push_cast; ring
    split
    · rename_i d4
      set P := H.popped
      have pa2 : 2 ≤ P.active := by show 2 ≤ H.active / 2; omega
      have pac : P.active < count l / 2 := by show H.active / 2 < count l / 2; have := a.active.2; have even := count_even l; omega
      have tc := Schedule.twin_cap l (H.active / 2)
      have pcur : (P.frame P.active).cur = 0 :=
        (shp.path H.active (UpPath.self _) a.active.1).2.1
      have ci : cIdx l P P.active = 0 := cIdx_zero pcur
      have sl : P.top.step + 1 ≤ 2 * capacity l (2 * P.active) := by
        have d := shp.drawn (H.active / 2) (by omega) pac
        rw [if_pos (show H.made (some n) (H.active / 2) from .inr ⟨rfl,rfl⟩)] at d
        have dlt : H.dr (H.active / 2) < count l := by unfold Heap.dr; omega
        have rm := a.real.room (H.dr (H.active / 2)) (by unfold Heap.dr; omega) dlt
        have dcap : capacity l (H.dr (H.active / 2)) = capacity l (2 * (H.active / 2)) := by
          have : H.dr (H.active / 2) = 2 * (H.active / 2) ∨
              H.dr (H.active / 2) = 2 * (H.active / 2) + 1 := by unfold Heap.dr; omega
          rcases this with e | e <;> rw [e]; rw [← tc]
        show (H.frame (H.active / 2)).step + 1 ≤ 2 * capacity l (2 * (H.active / 2))
        omega
      have RL := row_loops (l := l) P 0 L pa2 pac sl (Nat.zero_le _) ci
      obtain ⟨st,le⟩ := rowNext_steps (l := l) (L := L) P 0
      obtain ⟨T,D,F,A⟩ := rowNext_TD (l := l) (L := L) P 0
      have chn := rowNext_chi (l := l) (L := L) P 0
      have lpP : loopPot l P = Qpot l P + allowT l P (Finset.Ico 4 (count l)) + allowD l P := rfl
      unfold kappa
      dsimp only
      have : loopPot l (rowNext l P 0 L).H = Qpot l (rowNext l P 0 L).H +
          allowT l (rowNext l P 0 L).H (Finset.Ico 4 (count l)) + allowD l (rowNext l P 0 L).H := rfl
      have lpH : loopPot l H = Qpot l P + allowT l P (Finset.Ico 4 (count l)) + allowD l P := by
        rw [← lpp]; exact lpP
      rw [st,this,T,D,F,A,c134,ap,lpH,fp]
      split_ifs <;> push_cast <;> omega
    · rename_i d4
      have one : H.popped.active = 1 := by show H.active / 2 = 1; have := a.active.1; omega
      obtain ⟨lp,st⟩ := rootNext_loops (l := l) (L := L) H.popped one
      have chn := rootNext_chi (l := l) (L := L) H.popped
      have F : freeSlots l (rootNext l H.popped L).H = freeSlots l H.popped :=
        (rootNext_shape (l := l) (L := L) H.popped).2.1
      have A : (rootNext l H.popped L).H.active = H.popped.active :=
        (rootNext_shape (l := l) (L := L) H.popped).1
      have lo : L.loops ≤ (rootNext l H.popped L).L.loops := by
        unfold rootNext; split <;> (show L.loops ≤ L.loops + 4 * 0; omega)
      unfold kappa
      dsimp only
      rw [st,F,A,fp,c134,ap,← lpp]
      split_ifs <;> push_cast <;> omega
  | stopped => exact absurd rfl go

theorem free_mono {c : Config} (pr : PhaseReal l I Offer c s) (go : c.phase ≠ .stopped) :
    freeSlots l (succ l I h c).H ≤ freeSlots l c.H := by
  rcases trace_step (h := h) pr go with e | ⟨_,eh,_⟩
  · omega
  · rw [eh]

/-- The ledger of a search from the root seek, against the potential of the note. -/
theorem cost_le (B : Books l Inv) (offer : ∀ H t, RootHit l I H t → Offer H t)
    {H : Heap} {L : Ledger} {s : MachineState}
    (r : (detPhases (I := I) (h := h) B offer).Real ⟨H,.seek,L⟩ s) (one : H.active = 1) {n : ℕ}
    (live : ∀ i < n, ((succ l I h)^[i] ⟨H,.seek,L⟩).phase ≠ .stopped)
    (stop : ((succ l I h)^[n] ⟨H,.seek,L⟩).phase = .stopped) :
    ((succ l I h)^[n] ⟨H,.seek,L⟩).L.steps + potential l ((succ l I h)^[n] ⟨H,.seek,L⟩).H ≤
      L.steps + potential l H + 58 +
        (if ((succ l I h)^[n] ⟨H,.seek,L⟩).H.active = 1 then 0 else 12 * 320 + 2627) := by
  set c : Config := ⟨H,.seek,L⟩
  have D := (detPhases (I := I) (h := h) B offer).descent (psi l)
    (fun c s r nd => psi_step (h := h) r.1.1 nd) r live
  have run : ∀ i ≤ n,
      (((succ l I h)^[i] c).L.steps : ℤ) + kappa l ((succ l I h)^[i] c) ≤
        L.steps + kappa l c +
          (if ((succ l I h)^[i] c).phase = .stopped ∧ ((succ l I h)^[i] c).H.active ≠ 1
            then 2627 else 0) ∧
      freeSlots l ((succ l I h)^[i] c).H ≤ freeSlots l H := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨?_,le_rfl⟩
      have nd : ¬ (((succ l I h)^[0] c).phase = .stopped ∧ ((succ l I h)^[0] c).H.active ≠ 1) := by
        intro e
        have bad : Phase.seek = .stopped := e.1
        cases bad
      rw [if_neg nd, add_zero]
      exact le_rfl
    | succ i ih =>
      intro hi
      obtain ⟨p,f⟩ := ih (by omega)
      have nd := live i (by omega)
      simp only [nd, false_and, if_false, add_zero] at p
      obtain ⟨_,t,rt⟩ := D i (by omega)
      have cs := cost_step (h := h) (c := (succ l I h)^[i] c) rt.1 nd
      have fm := free_mono (h := h) (c := (succ l I h)^[i] c) rt.1.1 nd
      rw [Function.iterate_succ_apply']
      exact ⟨by omega,le_trans fm f⟩
  obtain ⟨p,f⟩ := run n le_rfl
  obtain ⟨_,act⟩ := steps_le B offer r (by intro e; cases e) live
  have lg := log_small act
  have k0 : kappa l c ≤ 294 * (freeSlots l H : ℤ) + 76 + loopPot l H := by
    show 294 * (freeSlots l H : ℤ) - 76 * (Nat.log 2 H.active : ℤ) + chi c + (loopPot l H : ℤ) ≤ _
    rw [one]
    have : chi c ≤ 76 := by
      show (if H.top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 76; split_ifs <;> omega
    simp only [Nat.log_one_right,Nat.cast_zero,mul_zero,sub_zero]
    omega
  set u := (succ l I h)^[n] c
  have ku : (294 * (freeSlots l u.H : ℤ) - 76 * (Nat.log 2 u.H.active : ℤ) + chi u +
      (loopPot l u.H : ℤ)) = kappa l u := rfl
  have pu : (potential l u.H : ℤ) = 320 * (freeSlots l u.H : ℤ) + loopPot l u.H := by
    unfold potential loopPot; push_cast; ring
  have ph : (potential l H : ℤ) = 320 * (freeSlots l H : ℤ) + loopPot l H := by
    unfold potential loopPot; push_cast; ring
  have hu : chi u = if u.H.active = 1 then 18 else 0 := by
    unfold chi
    rw [stop]
  have goal : ((u.L.steps + potential l u.H : ℕ) : ℤ) ≤
      ((L.steps + potential l H + 58 + (if u.H.active = 1 then 0 else 12 * 320 + 2627) : ℕ) : ℤ) := by
    push_cast
    rw [pu,ph]
    by_cases o : u.H.active = 1
    · rw [if_pos o]
      rw [if_pos o] at hu
      simp only [o, ne_eq, not_true_eq_false, and_false, if_false, add_zero] at p
      rw [← ku,hu,o] at p
      simp only [Nat.log_one_right,Nat.cast_zero,mul_zero,sub_zero] at p
      push_cast
      omega
    · rw [if_neg o]
      rw [if_neg o] at hu
      have p2 : (u.L.steps : ℤ) + kappa l u ≤ L.steps + kappa l c + 2627 := by
        split_ifs at p <;> omega
      rw [← ku,hu] at p2
      have : (Nat.log 2 u.H.active : ℤ) ≤ 10 := by exact_mod_cast lg
      push_cast
      omega
  exact_mod_cast goal

#print axioms row_loops
#print axioms cost_step
#print axioms free_mono
#print axioms cost_le

end
end Alias29.U2752.LogHeap.Logical.Traverse
