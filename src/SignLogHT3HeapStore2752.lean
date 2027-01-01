import SignLogHT3HeapIndex2752
import SignLogHT3WalkRecords2752

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3.Frames (addr lists capacity)
open SignerLog.HT3Walk (InList Lists Records listStart listEnd frame)
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {s : MachineState} {H : Heap} {j c i : Nat} {es : List Ent}
  {lr : Nat → Ent → Nat × Nat} {p : Word}

def Store (s : MachineState) (H : Heap) :=
  ∀ j, 2 ≤ j → j < 824 → ∃ c, c ≤ 2 * capacity j ∧
    Node s j (H j).es (if 412 ≤ j then tipLR else joinLR j) c

theorem store_initial (d : Descending s H H 823) : Store s H := by
  intro j lo hi
  have before := (d.pending j lo (by omega)).2
  split
  next tip => exact ⟨5,by rw [cap_tip tip]; decide,before.tip tip⟩
  next join =>
    have e : capacity j = capAt j := by rw [capacity,if_neg (by omega)]; rfl
    exact ⟨capAt j,by omega,(before.join (by omega)).1⟩

theorem store_final (d : FinishedFrames s H 1) : Store s H := by
  intro j lo hi
  have kid := (d j (by omega) hi).kid
  exact ⟨_,kid.cap,kid.node⟩

private theorem endpoints (v : Node s j es lr c) :
    listStart s j = (lists j).toNat ∧ listEnd s j = (lists j).toNat + 32 * es.length := by
  have eq : frameAt j 0 = frame j := BitVec.add_zero (addr j)
  have a := v.start
  have b := v.finish
  rw [startOf,eq] at a
  rw [endOf,eq] at b
  exact ⟨a,b⟩

theorem store_lists (st : Store s H) : Lists s := by
  intro j lo hi
  obtain ⟨c,hc,v⟩ := st j lo hi
  obtain ⟨a,b⟩ := endpoints v
  obtain ⟨al,_,_,_,low⟩ := out_facts j hi
  have cap := v.bound
  have wide := wideL j hi
  rw [a,b]
  exact ⟨by omega,al,by unfold MEMORY_BYTES; omega⟩

theorem slot_in (v : Node s j es lr c) (hi : j < 824) (hc : c ≤ 2 * capacity j)
    (ix : i < es.length) : InList s j (slotAt j i) := by
  obtain ⟨a,b⟩ := endpoints v
  have size := v.bound
  have wide := wideL j hi
  refine ⟨i,?_,?_⟩
  · rw [a]
    exact TopBatch.small (by omega)
  · rw [a,b]; omega

private theorem slot_of (v : Node s j es lr c) (ptr : InList s j p) :
    ∃ i, i < es.length ∧ p = slotAt j i := by
  obtain ⟨a,b⟩ := endpoints v
  obtain ⟨i,eq,room⟩ := ptr
  rw [a,b] at room
  rw [a] at eq
  refine ⟨i,by omega,?_⟩
  rw [slotAt,← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem link_word {x : Word} {k : Nat} (eq : half s p k = x.toNat) :
    Signer.SaveTop.ptr (s.getMem p) k = x := by
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact eq

theorem store_records (st : Store s H) (links : Links H) : Records s := by
  intro j lo hi p ptr b hb
  obtain ⟨c,_,v⟩ := st j lo (by omega)
  rw [if_neg (by omega)] at v
  obtain ⟨i,ix,rfl⟩ := slot_of v ptr
  have ok := links j lo hi _ (List.getElem_mem ix)
  have recd := v.slots i ix
  obtain ⟨k,cap,child⟩ := st (2*j+b) (by omega) (by omega)
  rcases show b = 0 ∨ b = 1 by omega with rfl|rfl
  · rw [link_word (x := slotAt (2*j) ((H j).es[i]).li) recd.left]
    exact slot_in child (by omega) cap ok.1
  · rw [link_word (x := slotAt (2*j+1) ((H j).es[i]).ri) recd.right]
    exact slot_in child (by omega) cap ok.2

#print axioms store_initial
#print axioms store_final
#print axioms store_lists
#print axioms slot_in
#print axioms store_records

/-! ### Retaining the selected top trees (`ReaderUpperAcross2752.md` §6) -/

def atTree (s : MachineState) (j : ℕ) (p : Word) : Tree → Prop
  | .low v k n =>
    j = k ∧ 412 ≤ j ∧ j < 824 ∧
    s.getMem p = Alias29.Images.FieldTree.nodeLo0 v ∧
    s.getMem (p + 8) = Alias29.Images.FieldTree.nodeLo1 v ∧
    half s (p + 16) 0 = n
  | .up v k a b =>
    j = k ∧ 2 ≤ j ∧ j < 412 ∧
    s.getMem p = Alias29.Images.FieldTree.nodeLo0 v ∧
    s.getMem (p + 8) = Alias29.Images.FieldTree.nodeLo1 v ∧
    atTree s (2 * j) (Signer.SaveTop.ptr (s.getMem (p + 16)) 0) a ∧
    atTree s (2 * j + 1) (Signer.SaveTop.ptr (s.getMem (p + 16)) 1) b

def atPair (s : MachineState) (a : Tree × Tree) : Prop :=
  atTree s 2 (s.getReg .x17) a.1 ∧ atTree s 3 (s.getReg .x18) a.2

theorem atTree_congr {s t : MachineState} (hm : t.mem = s.mem) :
    ∀ {j : ℕ} {p : Word} {tr : Tree}, atTree s j p tr → atTree t j p tr
  | _, _, .low _ _ _, ⟨hj, hlo, hhi, h0, h1, hn⟩ =>
    ⟨hj, hlo, hhi, by simp only [MachineState.getMem, hm]; exact h0,
      by simp only [MachineState.getMem, hm]; exact h1,
      by simp only [half, MachineState.getMem, hm]; exact hn⟩
  | _, _, .up _ _ _ _, ⟨hj, hlo, hhi, h0, h1, ha, hb⟩ =>
    ⟨hj, hlo, hhi, by simp only [MachineState.getMem, hm]; exact h0,
      by simp only [MachineState.getMem, hm]; exact h1,
      by simp only [MachineState.getMem, hm]; exact atTree_congr hm ha,
      by simp only [MachineState.getMem, hm]; exact atTree_congr hm hb⟩

theorem atPair_congr {s t : MachineState} {a : Tree × Tree}
    (hm : t.mem = s.mem) (h17 : t.getReg .x17 = s.getReg .x17)
    (h18 : t.getReg .x18 = s.getReg .x18) (h : atPair s a) : atPair t a :=
  ⟨by rw [h17]; exact atTree_congr hm h.1, by rw [h18]; exact atTree_congr hm h.2⟩

theorem atPick {s : MachineState} {S : Shape} {z : St} {i : ℕ}
    (wf : Wf S) (rep : Rep s S z) (ix : Indexed S z) (hi : i < z.es.length) :
    atTree s S.top (slotAt S.top i) (pick S z i) := by
  induction S generalizing z i with
  | tip j =>
    cases z with
    | join _ _ _ _ _ => exact ix.elim
    | tip es =>
      have hslot := rep.slots i hi
      have hv : St.at' (.tip es) i = es[i].v := by
        unfold St.at'; rw [List.getD_eq_getElem _ _ hi]
      change atTree s j (slotAt j i) (.low (St.at' (.tip es) i) j i)
      rw [hv]
      exact ⟨rfl, wf.1, wf.2, hslot.lo, hslot.hi, hslot.left⟩
  | join j sl sr ihl ihr =>
    cases z with
    | tip _ => exact ix.elim
    | join es l r st q =>
      obtain ⟨hlo, hhi, el, er, wl, wr⟩ := wf
      obtain ⟨nd, rl, rr⟩ := rep
      obtain ⟨_, il, ir, bounds, _⟩ := ix
      have hslot := nd.slots i hi
      have hget : es.getD i default = es[i] := List.getD_eq_getElem _ _ hi
      have hv : St.at' (.join es l r 0 []) i = es[i].v := by
        unfold St.at'; rw [hget]
      have hok := bounds es[i] (List.getElem_mem hi)
      change atTree s j (slotAt j i)
        (.up (St.at' (.join es l r 0 []) i) j (pick sl l (es.getD i default).li)
          (pick sr r (es.getD i default).ri))
      rw [hv, hget]
      refine ⟨rfl, hlo, hhi, hslot.lo, hslot.hi, ?_, ?_⟩
      · rw [link_word (x := slotAt (2 * j) es[i].li) hslot.left, ← el]
        exact ihl wl rl il hok.1
      · rw [link_word (x := slotAt (2 * j + 1) es[i].ri) hslot.right, ← er]
        exact ihr wr rr ir hok.2.1

theorem atPickH {s : MachineState} {H : Heap} {j i f : ℕ}
    (store : Store s H) (links : Links H) (lo : 2 ≤ j) (hi : j < 824)
    (room : 412 ≤ j * 2 ^ f) (valid : i < (H j).es.length) :
    atTree s j (slotAt j i) (pickH H f j i) := by
  induction f generalizing j i with
  | zero =>
    have htip : 412 ≤ j := by simpa using room
    obtain ⟨_, _, nd⟩ := store j lo hi
    rw [if_pos htip] at nd
    have hslot := nd.slots i valid
    have hv : atE (H j).es i = (H j).es[i].v := by
      unfold atE; rw [List.getD_eq_getElem _ _ valid]
    change atTree s j (slotAt j i) (.low (atE (H j).es i) j i)
    rw [hv]
    exact ⟨rfl, htip, hi, hslot.lo, hslot.hi, hslot.left⟩
  | succ f ih =>
    by_cases htip : 412 ≤ j
    · obtain ⟨_, _, nd⟩ := store j lo hi
      rw [if_pos htip] at nd
      have hslot := nd.slots i valid
      have hv : atE (H j).es i = (H j).es[i].v := by
        unfold atE; rw [List.getD_eq_getElem _ _ valid]
      change atTree s j (slotAt j i)
        (if 412 ≤ j then .low (atE (H j).es i) j i else _)
      rw [if_pos htip, hv]
      exact ⟨rfl, htip, hi, hslot.lo, hslot.hi, hslot.left⟩
    · have hlt : j < 412 := by omega
      obtain ⟨_, _, nd⟩ := store j lo hi
      rw [if_neg htip] at nd
      have hslot := nd.slots i valid
      have hget : (H j).es.getD i default = (H j).es[i] := List.getD_eq_getElem _ _ valid
      have hok := links j lo hlt (H j).es[i] (List.getElem_mem valid)
      change atTree s j (slotAt j i)
        (if 412 ≤ j then _ else
          let e := (H j).es.getD i default
          .up e.v j (pickH H f (2 * j) e.li) (pickH H f (2 * j + 1) e.ri))
      rw [if_neg htip]
      dsimp only
      rw [hget]
      refine ⟨rfl, lo, hlt, hslot.lo, hslot.hi, ?_, ?_⟩
      · rw [link_word (x := slotAt (2 * j) (H j).es[i].li) hslot.left]
        exact ih (by omega) (by omega) (by rw [pow_succ'] at room; omega) hok.1
      · rw [link_word (x := slotAt (2 * j + 1) (H j).es[i].ri) hslot.right]
        exact ih (by omega) (by omega) (by rw [pow_succ'] at room; omega) hok.2

#print axioms atTree_congr
#print axioms atPair_congr
#print axioms atPick
#print axioms atPickH
end Alias29.U2752.Top.Mem.SignerHeap
