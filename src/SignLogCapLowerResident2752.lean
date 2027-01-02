import SignLogCapLowerSuffix2752
import SignLogCapLowerSpatial2752
import SignRouteOfferStep
import SignLogCapLowerApart2752
import SignLogCapLowerEnter2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Signer.Scan.Stores.UpperOffer (Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open LowerFrames (count)
open LogHeads.Append (Bank pointer)
open LogHeads.Scan (Held saved cur)
variable {h : Hash} {l : Layer} {s t : MachineState} {j n : ℕ}
    {p d : Word} {xs : List Word} {head ends : Fin 128 → Word}
    {ps : Fin 128 → List Word}

theorem after_pointer (go : Again h l s t) (hi : 0xc0000 ≤ p.toNat) :
    pointer t p = pointer s p := by
  have high : 0xc0000 ≤ (alignToDword p).toNat := by
    rw [alignToDword_toNat]
    omega
  have e := go.done.frame (alignToDword p) (by
    unfold Away Outside Unchanged
    refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
    intro eq
    rw [eq] at high
    exact absurd high (by decide)) (by
      intro eq
      rw [eq] at high
      exact absurd high (by decide))
  rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,e]

theorem after_link (go : Again h l s t) (hi : j < count l)
    (len : n ≤ capacity l j) (a : live l j n p) :
    pointer t (p+28) = pointer s (p+28) := by
  have ok := room_live hi len a
  apply after_pointer go
  rw [ok.link hi]
  exact (ok.bounds hi).1.trans (Nat.le_add_right ..)

theorem after_bank (go : Again h l s t) (hi : j < count l)
    (len : n ≤ capacity l j) (high : ∀ i, 0xc0000 ≤ (head i).toNat)
    (a : Bank s head (live l j n) ps ends) :
    Bank t head (live l j n) ps ends :=
  a.frame (fun i => after_pointer go (high i)) (fun _ => after_link go hi len)

theorem after_cursor (go : Again h l s t) (root : s.getReg .x4 = 0x92040) :
    saved t = saved s := by
  have frame : t.getReg .x4 = s.getReg .x4 := congrArg Snapshot.node go.done.snapshot
  have e := go.done.frame (alignToDword (0x92040 + 28)) (by
    unfold Away Outside Unchanged
    decide) (by decide)
  unfold saved cur pointer
  rw [frame,root,WordMem.getWord32_eq,WordMem.getWord32_eq,e]

theorem after_suffix (go : Again h l s t) (root : s.getReg .x4 = 0x92040)
    (hi : j < count l) (len : n ≤ capacity l j)
    (a : Held s (live l j n) xs d) : Held t (live l j n) xs d :=
  a.frame (after_cursor go root) (fun _ => after_link go hi len)

theorem after_seek (go : Again h l s t) (pass : s.getReg .x7 = 0) :
    t.pc = (parent l).seek ∧ t.getReg .x7 = 0 :=
  ⟨go.next.pc.trans (if_pos pass), (congrArg Snapshot.pass go.done.snapshot).trans pass⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again)
open LowerFrames (count)
open LogHeads.Append (Bank pointer other_link)
structure Inside (l : Layer) (j : ℕ) (p : Word) : Prop where
  lo : (lists l j).toNat ≤ p.toNat
  hi : p.toNat+4 ≤ (lists l (j+1)).toNat

variable {h : Hash} {l : Layer} {s t : MachineState} {j k n : ℕ} {p q : Word}
    {ps : Fin 128 → List Word} {ends : Fin 128 → Word}

theorem Inside.ne (a : Inside l j p) (b : Inside l k q) (hj : j < count l)
    (hk : k < count l) (ne : j ≠ k) : p ≠ q := by
  intro eq
  subst q
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := monotone (show j+1 ≤ k from lt) hk.le
    have := a.hi
    have := b.lo
    omega
  · have := monotone (show k+1 ≤ j from gt) hj.le
    have := b.hi
    have := a.lo
    omega

theorem inside_head (a : j = 2 ∨ j = 3) (i : Fin 128) : Inside l j (head l j i) := by
  refine ⟨?_,(head_span a i).2⟩
  rw [head_num (wide l a).1]
  omega

theorem Room.inside (r : Room l j p) (hi : j < count l) : Inside l j (p+28) := by
  have := r.lo
  have := r.hi
  constructor
  · rw [r.link hi]
    omega
  · rw [r.link hi,list_step hi]
    omega

structure Resident (l : Layer) (j n : ℕ) (s : MachineState)
    (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  row : j = 2 ∨ j = 3
  size : n ≤ capacity l j
  bank : Bank s (head l j) (live l j n) ps ends
  len : ∀ i, (ps i).length ≤ n

theorem initial (idx : Indexed l s t) (a : j = 2 ∨ j = 3) :
    Resident l j 0 t (fun _ => []) (head l j) :=
  ⟨a,Nat.zero_le _,banks idx a,fun _ => le_rfl⟩

theorem Resident.valid (a : Resident l j n s ps ends) : j < count l :=
  (wide l a.row).1

theorem Resident.last (a : Resident l j n s ps ends) (i : Fin 128) :
    Inside l j (ends i) := by
  rcases (a.bank.chain i).end_cases with eq|⟨x,hx,eq⟩
  · rw [eq]
    exact inside_head a.row i
  rw [eq]
  exact (room_live a.valid a.size (a.bank.used i x hx)).inside a.valid

theorem Resident.resume (a : Resident l j n s ps ends) (go : Again h l s t) :
    Resident l j n t ps ends :=
  ⟨a.row,a.size,after_bank go a.valid a.size
    (fun i => (head_span a.row i).1) a.bank,a.len⟩

theorem Resident.write (a : Resident l j n s ps ends) (valid : accessValid p 4 = true)
    (apart : ∀ q, Inside l j q → p ≠ q) (v : BitVec 32)
    (mem : t.mem = (s.setWord32 p v).mem) : Resident l j n t ps ends := by
  have keep (q : Word) (inside : Inside l j q) (ok : accessValid q 4 = true) :
      pointer t q = pointer s q := by
    have e : pointer t q = pointer (s.setWord32 p v) q := by
      simp only [pointer,WordMem.getWord32_eq,MachineState.getMem,mem]
    exact e.trans (other_link valid ok (apart q inside) v)
  refine ⟨a.row,a.size,a.bank.frame ?_ ?_,a.len⟩
  · exact fun i => keep _ (inside_head a.row i) (a.bank.chain i).validSlot
  · intro x hx
    have r := room_live a.valid a.size hx
    exact keep _ (r.inside a.valid) (r.node a.valid).link
end

end Alias29.U2752.LogHeap.Meter
