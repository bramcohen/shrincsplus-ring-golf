import SignLogHeapStartSeek2752
import SignRouteOfferRoot

/-!
From the end of one lower search to the offer interface (setup note §2, "One round", piece A).

* `missPC_eq`: the heap search's miss label is `(parent l).pc 55`, the miss word of the offer
  code, on every layer.
* `RootHit.jump`: from a root hit the BEQ at `matchedPC l` (root frame, `x4 = x6`) reaches
  `(parent l).base` in one quiet step with every register and all memory kept.
* `RootHit.pair`: both operand addresses `x17`, `x18` are record entries (`Pair (regs t)`).
* `RootHit.veto_iff`: `Veto t ↔ H.veto = true`.
* `exit_sync`: two callback exits (`Callback.Exit`) with one status word, one count and one veto
  bit take the same branch: both stop with 4, both return 0, both resume with a positive count
  left, or both select (no veto) with their own children.
* `Outcome.stop`: an `Outcome` of the search reaches, in at most one quiet step with empty trace,
  a state `u` with `Stop p l u`, given the caller's child trail at the hit
  (`trail : ¬ Veto t → ∃ pairs, Trail p l pairs t`, the one named hypothesis; it is only used
  at a root hit with a positive count).
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Stop Trail)
open Signer.Scan.Stores.UpperOffer (Pair Entry regs)
open Signer.Scan.Stores.UpperOffer.Callback (Veto)
open LowerFrames (choose w count addr base addr_nat seekPC length resumePC)
open SignerLog.Scan.PathWindow (Quiet)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState}

theorem missPC_eq (l : Layer) : LogHeads.missPC l = (parent l).pc 55 := by
  cases l <;> rfl

theorem root_edge (l : Layer) : CodeAt SignerLog.image (matchedPC l) [0x24620063] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem matched_not_stop (l : Layer) (pc : t.pc = matchedPC l) :
    ¬ SignerLog.Scan.TargetStages.stop l t := by
  rintro (e|e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)

theorem miss_not_stop (l : Layer) (pc : t.pc = LogHeads.missPC l) :
    ¬ SignerLog.Scan.TargetStages.stop l t := by
  rintro (e|e|e) <;> rw [pc] at e <;> cases l <;> exact absurd e (by decide)

theorem quiet_one {im : Image} {cut : MachineState → Prop} {a b : MachineState} {n c : ℕ}
    (run : Steps im a n c b) (e : n = 1) (go : ¬ cut a) : Quiet im cut a b 1 := by
  cases run with
  | refl => cases e
  | step op st rest =>
    cases rest with
    | refl => exact .step go op st .refl
    | step => omega

/-- The root branch at the matched word jumps to the offer base. -/
theorem RootHit.jump (r : RootHit l I H t) :
    ∃ u, Quiet SignerLog.image (SignerLog.Scan.TargetStages.stop l) t u 1 ∧
      u.pc = (parent l).base ∧ (∀ x, u.getReg x = t.getReg x) ∧ u.mem = t.mem := by
  have root : t.getReg .x4 = t.getReg .x6 := by
    rw [r.frame,r.real.regs.root]; rfl
  have run := symRun_reloc Signer.Scan.Attached.Route.LowerCall.rootBranch (by decide)
    (root_edge l) t r.pc trivial
  have pres := SymState.regsPreserved (clob := [])
    (st := Signer.Scan.Attached.Route.LowerCall.rootBranch.res.st) rfl t
    (E.eval t Signer.Scan.Attached.Route.LowerCall.rootBranch.res.pc + (matchedPC l - 4096#64))
  refine ⟨_,?_,?_,fun x => pres x (by simp),rfl⟩
  · exact quiet_one run rfl (matched_not_stop l r.pc)
  · change (if t.getReg .x4 == t.getReg .x6 then 0x1240#64 else 0x1004#64) +
      (matchedPC l - 0x1000#64) = _
    rw [root,if_pos (by simp)]
    cases l <;> rfl

theorem entry_rec {j k : ℕ} (hj : j < count l) (hk : k < capacity l j) : Entry (recAddr l j k) := by
  have e := rec_toNat hj hk.le
  have fit := lists_fit hj
  have al := lists_align (Nat.le_of_lt hj)
  have lo := lists_low (Nat.le_of_lt hj)
  unfold Entry
  rw [e]
  omega

theorem rec_cur_ne {j k : ℕ} (hj : j < count l) (hk : k < capacity l j) :
    ((recAddr l j k) + 28).truncate 32 ≠ 0 := by
  intro e
  have n := congrArg BitVec.toNat e
  have r := rec_toNat hj hk.le
  have fit := lists_fit hj
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,r] at n
  have : (28 : Word).toNat = 28 := rfl
  rw [this,show (0 : BitVec 32).toNat = 0 from rfl] at n
  omega

theorem RootHit.pair (r : RootHit l I H t) : Pair (regs t) := by
  obtain ⟨y,m,cu,x17,x18⟩ := r.partner
  obtain ⟨k,hk,rfl⟩ := tagged_mem m
  have c4 := count_four l
  have pa2 : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have dr2 : 2 ≤ H.dr 1 ∧ H.dr 1 < count l := by unfold Heap.dr; omega
  have kc : k < capacity l (H.pa 1) := lt_of_lt_of_le hk (r.real.room _ pa2.1 pa2.2)
  have made : H.made none 1 := .inl (by rw [cu]; exact rec_cur_ne pa2.2 kc)
  have d := r.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at d
  have dc : (H.frame 1).step / 2 < capacity l (H.dr 1) := by
    have := r.real.room _ dr2.1 dr2.2
    omega
  have ey := entry_rec pa2.2 kc
  have ed := entry_rec dr2.2 dc
  refine ⟨?_,?_⟩
  · change Entry (t.getReg .x17)
    rw [x17]; split_ifs <;> assumption
  · change Entry (t.getReg .x18)
    rw [x18]; split_ifs <;> assumption

theorem RootHit.veto_iff (r : RootHit l I H t) : Veto t ↔ H.veto = true := by
  change t.getReg .x7 = 0 ∧ t.getReg .x26 ≠ 0 ↔ _
  rw [r.real.regs.batch,r.real.regs.veto]
  cases H.veto <;> decide

theorem trail_congr {p : Place} {pairs : Signer.Scan.Lower.Pairs} {u : MachineState}
    (tr : Trail p l pairs t) (rg : ∀ x, u.getReg x = t.getReg x) (mem : u.mem = t.mem) :
    Trail p l pairs u := by
  have gm : ∀ a, u.getMem a = t.getMem a := by
    intro a
    unfold MachineState.getMem
    rw [mem]
  refine ⟨(rg _).trans tr.left,(rg _).trans tr.right,⟨tr.trail.child,tr.trail.other,?_⟩,tr.lists⟩
  intro j hj
  rw [← tr.trail.next j hj]
  unfold Signer.Scan.Lower.children
  rw [gm]

/-- The end of one search reaches the offer interface in at most one quiet step. -/
theorem Outcome.stop {p : Place} (o : Traverse.Outcome l I H t)
    (trail : t.pc = matchedPC l → ¬ Veto t → ∃ pairs, Trail p l pairs t) :
    ∃ u k, Quiet SignerLog.image (SignerLog.Scan.TargetStages.stop l) t u k ∧ k ≤ 1 ∧
      Stop p l u ∧ (∀ x, u.getReg x = t.getReg x) ∧ u.mem = t.mem ∧
      (u.pc = (parent l).pc 55 ∨ (u.pc = (parent l).base ∧ RootHit l I H t)) := by
  rcases o with ⟨real,pc,_⟩ | r
  · refine ⟨t,0,.refl,by omega,⟨real.regs.control,.inl (pc.trans (missPC_eq l)),?_,?_⟩,
      fun _ => rfl,rfl,.inl (pc.trans (missPC_eq l))⟩
    · intro e; rw [pc,missPC_eq] at e; cases l <;> exact absurd e (by decide)
    · intro e; rw [pc,missPC_eq] at e; cases l <;> exact absurd e (by decide)
  · obtain ⟨u,q,upc,rg,mem⟩ := r.jump
    have same : regs u = regs t := by
      unfold regs; simp only [rg]
    refine ⟨u,1,q,le_rfl,⟨(rg _).trans r.real.regs.control,.inr upc,fun _ _ => same ▸ r.pair,
      fun _ _ nv => ?_⟩,rg,mem,.inr ⟨upc,r⟩⟩
    have nv' : ¬ Veto t := by
      unfold Veto at nv ⊢; rw [same] at nv; exact nv
    obtain ⟨pairs,tr⟩ := trail r.pc nv'
    exact ⟨pairs,trail_congr tr rg mem⟩

open Signer.Scan.Stores.UpperOffer (Tree Children count)

/-- Two callback exits with one status, one count and one veto bit take the same branch. -/
theorem exit_sync {h : Tree} {s₁ s₂ t₁ t₂ : MachineState} {x : Word}
    (e₁ : Signer.Scan.Stores.UpperOffer.Callback.Exit h s₁ t₁ x)
    (e₂ : Signer.Scan.Stores.UpperOffer.Callback.Exit h s₂ t₂ x) (cnt : count s₁ = count s₂)
    (veto : Veto s₁ ↔ Veto s₂) :
    (Signer.Scan.Stores.UpperOffer.Callback.Back h t₁ 4 ∧ Signer.Scan.Stores.UpperOffer.Callback.Back h t₂ 4) ∨ (Signer.Scan.Stores.UpperOffer.Callback.Back h t₁ 0 ∧ Signer.Scan.Stores.UpperOffer.Callback.Back h t₂ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Resume h s₁ t₁ ∧ Signer.Scan.Stores.UpperOffer.Callback.Resume h s₂ t₂ ∧ count s₁ - 1 ≠ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Back h t₁ 1 ∧ Signer.Scan.Stores.UpperOffer.Callback.Back h t₂ 1 ∧ ¬ Veto s₁ ∧ Children s₁ (regs s₁) t₁ ∧
        Children s₂ (regs s₂) t₂) := by
  cases e₁ with
  | stop f₁ b₁ =>
    cases e₂ with
    | stop _ b₂ => exact .inl ⟨b₁,b₂⟩
    | last n _ _ | resume n _ _ => rw [f₁] at n; exact absurd n (by decide)
    | veto y _ _ | select y _ _ _ => rw [f₁] at y; exact absurd y (by decide)
  | last n₁ m₁ b₁ =>
    cases e₂ with
    | stop f _ => rw [n₁] at f; exact absurd f (by decide)
    | last _ _ b₂ => exact .inr (.inl ⟨b₁,b₂⟩)
    | resume _ m _ => rw [← cnt] at m; exact absurd m₁ m
    | veto y _ _ | select y _ _ _ => rw [n₁] at y; exact absurd y (by decide)
  | resume n₁ m₁ g₁ =>
    cases e₂ with
    | stop f _ => rw [n₁] at f; exact absurd f (by decide)
    | last _ m _ => rw [← cnt] at m; exact absurd m m₁
    | resume _ _ g₂ => exact .inr (.inr (.inl ⟨g₁,g₂,m₁⟩))
    | veto y _ _ | select y _ _ _ => rw [n₁] at y; exact absurd y (by decide)
  | veto y₁ v₁ b₁ =>
    cases e₂ with
    | stop f _ => rw [y₁] at f; exact absurd f (by decide)
    | last n _ _ | resume n _ _ => rw [y₁] at n; exact absurd n (by decide)
    | veto _ _ b₂ => exact .inr (.inl ⟨b₁,b₂⟩)
    | select _ g _ _ => exact absurd (veto.mp v₁) g
  | select y₁ g₁ b₁ c₁ =>
    cases e₂ with
    | stop f _ => rw [y₁] at f; exact absurd f (by decide)
    | last n _ _ | resume n _ _ => rw [y₁] at n; exact absurd n (by decide)
    | veto _ v _ => exact absurd (veto.mpr v) g₁
    | select _ _ b₂ c₂ => exact .inr (.inr (.inr ⟨b₁,b₂,g₁,c₁,c₂⟩))

end Alias29.U2752.LogHeap.Logical
