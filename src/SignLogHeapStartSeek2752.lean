import SignLogHeapSearchDet2752
import SignLogInstaller2752

/-!
The root start of one lower search (transcription of `SignLogInstalledGridLowerSetup2752.md` §1).

Take the state immediately after `LogHeap.install` in `setup_prefix`, before `first_run`. There the
pc is `seekPC l`, `x4 = 0x92040 = addr 1`, every frame descriptor holds its installed fields and
both root children's 128 bucket heads are zero.

* `H₀`, `L₀`: the empty heap at the root (every frame `⟨[],0,0⟩`, active frame 1, no veto) and the
  zero ledger.
* `Source l I s`: the saved tree word at `0xb2008` and the nine words of each tip triple are the
  inputs `I`. `inputsOf l s` reads `I` from `s` (zero outside the triples), and `source_of` gives
  `Source l (inputsOf l s) s`; `inputsOf_congr`: two states that agree on those words give the
  same inputs.
* `cleared_pointer`: a cleared head area reads a zero pointer at every bucket cell.
* `startSeek`: from `resumePC l` the ten port steps and the install run, with empty trace and at
  most `10 + (403 + 74 * length l)` steps, reach a state `t` with `LogHeap.Ready l s t` and
  `AtSeek l I H₀ t`.
* `shape_zero`: `Shape l H₀ none`.
* `start_pair`: two stage entries at `resumePC l` with the same `Source` inputs, on one hash `h`:
  the same stopping index `n`, end configuration `succ^[n] ⟨H₀,.seek,L₀⟩` (Miss or `RootHit`) and
  query list `trail l I h ⟨H₀,.seek,L₀⟩ n`, from setup through the search, and the same end case
  (both Miss, or both root hits with the same `x17`, `x18`). End states and lengths
  stay per run. This is `search_pair` with `Inv` always true (`books_true`).

Hypotheses of `startSeek`: `pc : s.pc = resumePC l`, `x2 : s.getReg .x2 = 0x18d0` (the state
register of `Regs`) and `src : Source l I s`. Jointly satisfiable: `Source` holds with
`I := inputsOf l s` for every `s`, and the other two are facts of the stage entry. The caller
frame (link, target, digit, pad, table) is not restated: `LogHeap.Ready.mem` carries every word
outside the heap area.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base addr_nat seekPC length resumePC)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open LogHeads.Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {l : Layer} {I : Inputs} {s t : MachineState}

/-- The empty heap at the root. -/
def H₀ : Heap := ⟨fun _ => ⟨[],0,0⟩,1,false⟩

/-- The zero ledger. -/
def L₀ : Ledger := ⟨0,0,0,0,0⟩

/-- The saved tree word and the tip triples of `s` are the inputs `I`. -/
def Source (l : Layer) (I : Inputs) (s : MachineState) : Prop :=
  s.getMem 0xb2008 = I.tree ∧ ∀ f, f < leaves l → ∀ k, k < 9 → s.getMem (source f k) = I.triple f k

/-- The inputs read from a state. -/
def inputsOf (l : Layer) (s : MachineState) : Inputs :=
  ⟨fun f k => if f < leaves l ∧ k < 9 then s.getMem (source f k) else 0,s.getMem 0xb2008⟩

theorem source_of (l : Layer) (s : MachineState) : Source l (inputsOf l s) s :=
  ⟨rfl,fun f hf k hk => by simp [inputsOf,hf,hk]⟩

theorem inputsOf_congr {s₁ s₂ : MachineState} (tree : s₁.getMem 0xb2008 = s₂.getMem 0xb2008)
    (tri : ∀ f, f < leaves l → ∀ k, k < 9 → s₁.getMem (source f k) = s₂.getMem (source f k)) :
    inputsOf l s₁ = inputsOf l s₂ := by
  unfold inputsOf
  rw [tree]
  congr 1
  funext f k
  by_cases e : f < leaves l ∧ k < 9
  · rw [if_pos e,if_pos e,tri f e.1 k e.2]
  · rw [if_neg e,if_neg e]

theorem extract_zero (k : ℕ) : extractWord32 (0 : Word) k = 0 := by
  unfold extractWord32
  simp

/-- A cleared head area reads a zero pointer at every bucket cell. -/
theorem cleared_pointer {p q : Word} {v : MachineState}
    (c : LogHeads.Cleared p q 64 v t) (al : p.toNat % 8 = 0) (hp : p.toNat + 512 ≤ 2 ^ 32)
    {a : ℕ} (ha : a < 128) : pointer t (p + w (4 * a)) = 0 := by
  unfold pointer
  rw [WordMem.getWord32_eq]
  have e : alignToDword (p + w (4 * a)) = LogHeads.slot p (a / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,LogHeads.slot,BitVec.toNat_add,BitVec.toNat_add]
    simp only [w,BitVec.toNat_ofNat]
    omega
  rw [e,c.zero (a / 2) (by omega) _ (.inl rfl),extract_zero]
  rfl

theorem heads_range (l : Layer) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    (heads l j).toNat % 8 = 0 ∧ 0xb1000 ≤ (heads l j).toNat ∧ (heads l j).toNat ≤ 0x300000 := by
  rcases hj with rfl | rfl <;> cases l <;> decide +kernel

theorem cell_eq (l : Layer) (j a : ℕ) : cell l j a = heads l j + w (4 * a) := rfl

theorem cell_valid (l : Layer) {j a : ℕ} (hj : j = 2 ∨ j = 3) (ha : a < 128) :
    accessValid (cell l j a) 4 = true := by
  obtain ⟨al,lo,hi⟩ := heads_range l j hj
  have n : (cell l j a).toNat = (heads l j).toNat + 4 * a := by
    rw [cell_eq,BitVec.toNat_add]
    simp only [w,BitVec.toNat_ofNat]
    omega
  apply accessValid_of_nat <;> rw [n]
  · unfold MEMORY_BYTES; omega
  · omega

theorem recAddr_zero (l : Layer) (j : ℕ) : recAddr l j 0 = lists l j := by
  simp [recAddr,w]

theorem tagged_nil (l : Layer) (j a : ℕ) : tagged l ⟨[],0,0⟩ j a = [] := rfl

/-- The root realization right after the install run. -/
theorem start_real (ready : LogHeap.Ready l s t) (x2 : s.getReg .x2 = 0x18d0)
    (src : Source l I s) : Realizes l I H₀ t := by
  obtain ⟨p,_,idx⟩ := ready.heap
  obtain ⟨v,_,clr⟩ := idx.cleared
  refine ⟨fun j lo hi => ?_,fun j lo hi => ?_,fun j lo hi => (ready.read j lo hi).step,
    fun j lo hi => (ready.read j lo hi).cur,fun j _ _ => Nat.zero_le _,rfl,
    fun j _ _ k hk => absurd hk (by simp [H₀]),fun j hj a ha => ?_,fun f hf k hk => ?_,?_,?_⟩
  · have f := ready.read j lo hi
    exact ⟨f.start,f.limit,f.modulus,f.left,f.parent,f.header,f.triple,f.out,f.used,f.stop⟩
  · have f := (ready.read j lo hi).finish
    show t.getWord32 (addr j + 4) = (recAddr l j 0).truncate 32
    rw [recAddr_zero]; exact f
  · refine ⟨cell l j a,?_⟩
    show Chain t (cell l j a) (tagged l ⟨[],0,0⟩ j a) (cell l j a)
    rw [tagged_nil]
    obtain ⟨al,lo,hi⟩ := heads_range l j hj
    refine Chain.nil (cell_valid l hj ha) ?_
    rw [cell_eq]
    rcases hj with rfl | rfl
    · exact cleared_pointer clr al (by omega) ha
    · have c' : LogHeads.Cleared (heads l 3) (heads l 2) 64 v t :=
        ⟨fun i hi b hb => clr.zero i hi b hb.symm,fun b hb => clr.other b (fun i hi => (hb i hi).symm)⟩
      exact cleared_pointer c' al (by omega) ha
  · have f992 : f < 992 := by revert hf; cases l <;> simp [leaves,choose] <;> omega
    have sn : (source f k).toNat = 0x80000 + 72 * f + 8 * k := by
      simp only [source,w,BitVec.toNat_ofNat]
      omega
    have lt : (source f k).toNat < base 1 := by
      rw [sn]; unfold base; omega
    rw [ready.mem _ ?_ ?_ (.inl lt),src.2 f hf k hk]
    · intro e; have h1 := congrArg BitVec.toNat e
      rw [sn,show BitVec.toNat (0x2008 : Word) = 0x2008 from rfl] at h1; omega
    · intro e; have h1 := congrArg BitVec.toNat e
      rw [sn,show BitVec.toNat (0xb2010 : Word) = 0xb2010 from rfl] at h1; omega
  · exact ready.index.trans src.1
  · exact ⟨ready.state.trans x2,ready.control,ready.mode,ready.root,ready.batch,ready.packet,
      ready.size,ready.output,ready.saved,ready.radix⟩

/-- The empty root heap has the shape of a search start. -/
theorem shape_zero (l : Layer) : Shape l H₀ none := by
  have nm : ∀ a, ¬ H₀.made none a := by
    intro a m
    rcases m with c | ⟨c,_⟩
    · exact c rfl
    · cases c
  refine ⟨fun u hu h2 => absurd hu.le (by change ¬ u ≤ 1; omega),fun n e => (by cases e),
    fun a _ _ => ?_,fun a _ _ => (by simp [H₀]),fun a _ _ c => absurd rfl c,
    ⟨fun m => absurd m (nm 1),fun c => absurd rfl c⟩⟩
  rw [if_neg (nm a)]
  simp [H₀]

theorem count_one (l : Layer) : 1 < count l := by cases l <;> decide

/-- From `resumePC` the ports and the install run reach the root seek of the empty heap. -/
theorem startSeek (h : Hash) (pc : s.pc = resumePC l) (x2 : s.getReg .x2 = 0x18d0)
    (src : Source l I s) :
    ∃ t b, Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t b ∧ TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t b [] ∧
      b ≤ 10 + (403 + 74 * length l) ∧ LogHeap.Ready l s t ∧ AtSeek l I H₀ t := by
  obtain ⟨t₁,p₁,q₁,port⟩ := SignerLog.Scan.PathWindow.ports_prefix (l := l) h pc
  have one : ∀ v : MachineState, (LowerFrames.start l).toNat ≤ v.pc.toNat →
      v.pc.toNat < (LowerFrames.start l).toNat + 4 * (LogHeap.words l).length → ¬ SignerLog.Scan.TargetStages.stop l v := by
    intro v lo hi
    rw [LogHeap.code_length] at hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have free : ∀ v : MachineState, 0x3be8 ≤ v.pc.toNat → v.pc.toNat < 0x3c18 → ¬ SignerLog.Scan.TargetStages.stop l v := by
    intro v lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨r,k,c,_,q,kc,cc,exit⟩ :=
    LogHeap.install (LogHeap.installed l) LogHeads.clearSite port.pc one free
  obtain ⟨a,d⟩ := q.sound h
  have ready := LogHeap.prepare port exit
  refine ⟨r,10 + k,p₁.trans a,q₁.trans d,by omega,ready,
    ⟨start_real ready x2 src,exit.pc,⟨le_rfl,count_one l⟩,?_⟩⟩
  rw [exit.root]; rfl

/-- Two stage entries with the same inputs: same end configuration, same end case and same query
list. -/
theorem start_pair (h : Hash) {s₁ s₂ : MachineState}
    (pc₁ : s₁.pc = resumePC l) (x₁ : s₁.getReg .x2 = 0x18d0) (src₁ : Source l I s₁)
    (pc₂ : s₂.pc = resumePC l) (x₂ : s₂.getReg .x2 = 0x18d0) (src₂ : Source l I s₂) :
    ∃ n t₁ k₁ t₂ k₂, ((Traverse.succ l I h)^[n] ⟨H₀,.seek,L₀⟩).phase = .stopped ∧
      Traverse.Outcome l I ((Traverse.succ l I h)^[n] ⟨H₀,.seek,L₀⟩).H t₁ ∧
      Traverse.Outcome l I ((Traverse.succ l I h)^[n] ⟨H₀,.seek,L₀⟩).H t₂ ∧
      ((t₁.pc = LogHeads.missPC l ∧ t₂.pc = LogHeads.missPC l) ∨
        (RootHit l I ((Traverse.succ l I h)^[n] ⟨H₀,.seek,L₀⟩).H t₁ ∧
          RootHit l I ((Traverse.succ l I h)^[n] ⟨H₀,.seek,L₀⟩).H t₂ ∧
          t₁.getReg .x17 = t₂.getReg .x17 ∧ t₁.getReg .x18 = t₂.getReg .x18)) ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₁ t₁ k₁ ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₁ t₁ k₁
        (Traverse.trail l I h ⟨H₀,.seek,L₀⟩ n) ∧
      Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s₂ t₂ k₂ ∧
      TracePrefix h (SignerLog.Scan.TargetStages.stop l) s₂ t₂ k₂
        (Traverse.trail l I h ⟨H₀,.seek,L₀⟩ n) := by
  obtain ⟨u₁,b₁,p₁,q₁,_,_,a₁⟩ := startSeek h pc₁ x₁ src₁
  obtain ⟨u₂,b₂,p₂,q₂,_,_,a₂⟩ := startSeek h pc₂ x₂ src₂
  obtain ⟨n,t₁,k₁,t₂,k₂,dn,o₁,o₂,sy,pp₁,tr₁,_,pp₂,tr₂,_⟩ :=
    Traverse.search_pair (h := h) (Traverse.books_true l) a₁ a₂ (L := L₀) trivial (shape_zero l)
  exact ⟨n,t₁,b₁ + k₁,t₂,b₂ + k₂,dn,o₁,o₂,sy,p₁.trans pp₁,q₁.trans tr₁,p₂.trans pp₂,q₂.trans tr₂⟩

end Alias29.U2752.LogHeap.Logical
