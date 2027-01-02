import SignLogHeapStartSeek2752
import SignRouteOfferRoot
import SignUpperTree

namespace Alias29.U2752.LogHeap.Logical
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Stop Trail)
open Signer.Scan.Stores.UpperOffer (Pair Entry regs)
open Signer.Scan.Stores.UpperOffer.Callback (Veto)
open LowerFrames (count base)
open SignerLog.Scan.PathWindow (Quiet)
open Uniform2752.Digest (Place)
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open Signer.Scan.Stores.UpperOffer (regs Tree Children count words)
open Signer.Scan.Stores.UpperOffer.Callback (Veto status drawn Completed)
open LowerFrames (count length)
variable {l : Layer} {I I₁ I₂ : Inputs} {H : Heap} {s t t₁ t₂ : MachineState}


structure Side (l : Layer) (s₁ s₂ : MachineState) : Prop where
  digit : s₁.getMem (parent l).offset = s₂.getMem (parent l).offset
  parent : s₁.getMem 4320 >>> (parent l).shift = s₂.getMem 4320 >>> (parent l).shift
  target : s₁.getMem 0x18f0 = s₂.getMem 0x18f0
  pad : s₁.getMem 0x18f8 = s₂.getMem 0x18f8
  count : count s₁ = count s₂


def Same (u t : MachineState) : Prop := (∀ x, u.getReg x = t.getReg x) ∧ u.mem = t.mem

theorem Same.mem {u : MachineState} (e : Same u t) (a : Word) : u.getMem a = t.getMem a := by
  unfold MachineState.getMem
  rw [e.2]

theorem Same.word32 {u : MachineState} (e : Same u t) (a : Word) :
    u.getWord32 a = t.getWord32 a := by
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,e.mem]

theorem Side.refl (l : Layer) (s : MachineState) : Side l s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Side.congr {u₁ u₂ : MachineState} (sd : Side l t₁ t₂) (e₁ : Same u₁ t₁)
    (e₂ : Same u₂ t₂) : Side l u₁ u₂ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [e₁.mem,e₂.mem]; exact sd.digit
  · rw [e₁.mem,e₂.mem]; exact sd.parent
  · rw [e₁.mem,e₂.mem]; exact sd.target
  · rw [e₁.mem,e₂.mem]; exact sd.pad
  · unfold Signer.Scan.Stores.UpperOffer.count; rw [e₁.word32,e₂.word32]; exact sd.count

theorem query_congr {u : MachineState} (h : Tree) (e : Same u t) : Signer.Scan.Stores.UpperOffer.query h u = Signer.Scan.Stores.UpperOffer.query h t := by
  unfold Signer.Scan.Stores.UpperOffer.query
  congr 1
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [Signer.Scan.Stores.UpperOffer.words,e.mem,e.1]


theorem RootHit.slots (r : RootHit l I H t) :
    (∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      t.getReg .x17 = recAddr l j k) ∧
    (∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      t.getReg .x18 = recAddr l j k) := by
  obtain ⟨y,m,cu,x17,x18⟩ := r.partner
  obtain ⟨k,hk,rfl⟩ := tagged_mem m
  have c4 := count_four l
  have pa2 : 2 ≤ H.pa 1 ∧ H.pa 1 < count l := by unfold Heap.pa; omega
  have dr2 : 2 ≤ H.dr 1 ∧ H.dr 1 < count l := by unfold Heap.dr; omega
  have kc : k < capacity l (H.pa 1) := lt_of_lt_of_le hk (r.real.room _ pa2.1 pa2.2)
  have made : H.made none 1 := .inl (by rw [cu]; exact rec_cur_ne pa2.2 kc)
  have d := r.shape.drawn 1 le_rfl (by omega)
  rw [if_pos made] at d
  have dk : (H.frame 1).step / 2 < (H.frame (H.dr 1)).recs.length := by omega
  have A : ∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      recAddr l (H.pa 1) _ = recAddr l j k := ⟨_,_,hk,pa2.1,pa2.2,rfl⟩
  have B : ∃ j k, ∃ _ : k < (H.frame j).recs.length, 2 ≤ j ∧ j < count l ∧
      recAddr l (H.dr 1) ((H.frame 1).step / 2) = recAddr l j k := ⟨_,_,dk,dr2.1,dr2.2,rfl⟩
  refine ⟨?_,?_⟩
  · rw [x17]; split_ifs
    · exact A
    · exact B
  · rw [x18]; split_ifs
    · exact B
    · exact A


theorem rec_words {I₁ I₂ : Inputs} (a₁ : Realizes l I₁ H t₁) (a₂ : Realizes l I₂ H t₂)
    {j k : ℕ} (hk : k < (H.frame j).recs.length) (j2 : 2 ≤ j) (jc : j < count l) :
    t₁.getMem (recAddr l j k) = t₂.getMem (recAddr l j k) ∧
      t₁.getMem (recAddr l j k + 8) = t₂.getMem (recAddr l j k + 8) :=
  ⟨(a₁.recs j j2 jc k hk).lo.trans (a₂.recs j j2 jc k hk).lo.symm,
    (a₁.recs j j2 jc k hk).hi.trans (a₂.recs j j2 jc k hk).hi.symm⟩


theorem query_eq (r₁ : RootHit l I₁ H t₁) (r₂ : RootHit l I₂ H t₂) (sd : Side l t₁ t₂) :
    Signer.Scan.Stores.UpperOffer.query (parent l) t₁ = Signer.Scan.Stores.UpperOffer.query (parent l) t₂ := by
  obtain ⟨e17,e18⟩ := Traverse.RootHit.same r₁ r₂
  obtain ⟨⟨j,k,hk,j2,jc,a17⟩,⟨j',k',hk',j2',jc',a18⟩⟩ := r₁.slots
  have w17 := rec_words r₁.real r₂.real hk j2 jc
  have w18 := rec_words r₁.real r₂.real hk' j2' jc'
  unfold Signer.Scan.Stores.UpperOffer.query
  congr 1
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp only [Signer.Scan.Stores.UpperOffer.words]
  · rw [sd.digit]
  · rw [sd.parent]
  · rw [← e17,a17]; exact w17.1
  · rw [← e17,a17]; exact w17.2
  · rw [← e18,a18]; exact w18.1
  · rw [← e18,a18]; exact w18.2


theorem status_eq (sd : Side l t₁ t₂) (h : Tree) (a : BitVec 256) :
    status h t₁ a = status h t₂ a := by
  simp only [status,drawn,sd.target,sd.pad]


theorem offer_sync (hash : Hash) {u₁ u₂ v₁ v₂ : MachineState}
    (c₁ : Completed (parent l) u₁ v₁ (hash (Signer.Scan.Stores.UpperOffer.query (parent l) u₁)))
    (c₂ : Completed (parent l) u₂ v₂ (hash (Signer.Scan.Stores.UpperOffer.query (parent l) u₂)))
    (q : Signer.Scan.Stores.UpperOffer.query (parent l) u₁ = Signer.Scan.Stores.UpperOffer.query (parent l) u₂) (sd : Side l u₁ u₂)
    (veto : Veto u₁ ↔ Veto u₂) :
    (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 4 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 4) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 0 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Resume (parent l) u₁ v₁ ∧
        Signer.Scan.Stores.UpperOffer.Callback.Resume (parent l) u₂ v₂ ∧ count u₁ - 1 ≠ 0) ∨
      (Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₁ 1 ∧
        Signer.Scan.Stores.UpperOffer.Callback.Back (parent l) v₂ 1 ∧ ¬ Veto u₁ ∧
        Children u₁ (regs u₁) v₁ ∧ Children u₂ (regs u₂) v₂) := by
  have e₂ := c₂.exit
  rw [← q,← status_eq sd] at e₂
  exact exit_sync c₁.exit e₂ sd.count veto
end

end Alias29.U2752.LogHeap.Logical
