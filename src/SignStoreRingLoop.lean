import SignStoreRingRecord
import SignHistoryRetry

/-! Header, 46 metadata records, and entry to the ordinary ring.
Only the starting PC is required. The metadata recurrence follows
Alias29RingRoute with the current image and no stack spill. -/
namespace Alias29.U2752.Signer.Scan.Stores.RingMeta
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

def header (s : MachineState) := (s.getMem 4320 <<< (8 : Nat)) ||| 231#64
def bits (s : MachineState) : Nat → Word
  | 0 => s.getMem 4360
  | i+1 => bits s i >>> (1 : Nat)
def position (s : MachineState) : Nat → Word
  | 0 => s.getMem 4368
  | i+1 => reduce (next (position s i) (bits s i))
def item (s : MachineState) (i : Nat) :=
  packed (s.getMem (slot i)) (position s (i+1))
    (reduce (next (position s i) (bits s i) ^^^ 1)) (bits s i &&& 1)
    (s.getByte (capAt i)) (s.getByte (digitAt i))

def Frame (s t : MachineState) (i : Nat) : Prop :=
  ∀ a, a ≠ 4096 → a ≠ 4112 → (∀ j, j < i → a ≠ slot j) → t.getMem a = s.getMem a

structure Row (s t : MachineState) (i : Nat) : Prop where
  atLoop : t.pc = if i < 46 then pc 19 else pc 40
  cur : Cursor t i
  width : t.getReg .x23 = 2049#64
  x : t.getReg .x6 = position s i
  y : t.getReg .x7 = bits s i
  state : t.getReg .x2 = s.getReg .x2
  hash : t.getReg .x5 = 0
  len : t.getReg .x11 = 64
  result : t.getReg .x12 = 4160
  head : t.getMem 4096 = header s
  pad : t.getMem 4112 = 0
  saved : ∀ j, j < i → t.getMem (slot j) = item s j
  frame : Frame s t i

variable {s t u : MachineState} {i j : Nat}

/-- Number of subtractions selected by the metadata loop on the first i slots. -/
def extras (s : MachineState) : Nat → Nat
  | 0 => 0
  | i+1 => extras s i + adjustments (next (position s i) (bits s i))

theorem extras_le (s : MachineState) (i : Nat) : extras s i ≤ 2*i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have := adjustment_le (next (position s i) (bits s i))
    rw [extras]
    omega

private theorem begin_loop {im : Image} (block : CodeAt im 0x69cc code)
    (hp : s.pc = 0x69cc) :
    ∃ t, Steps im s 19 19 t ∧ Row s t 0 := by
  have r := run_at block 0 19 init (by decide) s hp trivial
  refine ⟨_,r,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    fun j e => (Nat.not_lt_zero j e).elim,?_⟩
  intro a ne np _
  change (if a = 4112 then 0 else if a = 4096 then header s else s.getMem a) = _
  rw [if_neg np,if_neg ne]

private theorem outside (hi : i < 46) (a : Word) (ha : a.toNat < 5184) : a ≠ slot i := by
  rintro rfl; rw [slot_nat hi] at ha; omega

private theorem fresh (hi : i < 46) (hj : j < i) : slot j ≠ slot i := by
  intro e
  have b := congrArg BitVec.toNat e
  rw [slot_nat (by omega),slot_nat hi] at b
  omega

private theorem Row.byte (r : Row s t i) (hi : i < 46) (a : Word)
    (ha : a = capAt i ∨ a = digitAt i) : t.getByte a = s.getByte a := by
  have large : 5120 ≤ (alignToDword a).toNat := by
    rw [alignToDword_toNat]
    rcases ha with rfl|rfl <;> simp only [capAt,digitAt,BitVec.toNat_ofNat] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  rw [MachineState.getByte,r.frame]
  · rfl
  · intro e; rw [e] at large; exact absurd large (by decide)
  · intro e; rw [e] at large; exact absurd large (by decide)
  · intro j hj
    exact disjoint hi (by omega) a ha

private theorem step {im : Image} (block : CodeAt im 0x69cc code)
    (row : Row s t i) (hi : i < 46) :
    ∃ u j, Steps im t j j u ∧ j = 19 + adjustments (next (position s i) (bits s i)) ∧ Row s u (i+1) := by
  obtain ⟨v,k,r,cost,e,x,y,b,z,g,f⟩ := positions_at block (row.atLoop.trans (if_pos hi)) row.width
  rw [draw,row.x,row.y] at cost
  have cursor : Cursor v i :=
    ⟨(g _ (by decide)).trans row.cur.addr,(g _ (by decide)).trans row.cur.index,
     (g _ (by decide)).trans row.cur.port,(g _ (by decide)).trans row.cur.table,
     (g _ (by decide)).trans row.cur.limit⟩
  obtain ⟨u,q,p,c,m,w⟩ := store_at block hi cursor e
  have mem (a) : v.getMem a = t.getMem a := by rw [MachineState.getMem,f]; rfl
  have byt (a) : v.getByte a = t.getByte a := by rw [MachineState.getByte,mem]; rfl
  refine ⟨u,_,r.trans q,by omega,p,c,
    (m _ (by decide)).trans ((g _ (by decide)).trans row.width),?_,?_,
    (m _ (by decide)).trans ((g _ (by decide)).trans row.state),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.hash),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.len),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.result),?_,?_,?_,?_⟩
  · rw [m _ (by decide),x,draw,row.x,row.y,position]
  · rw [m _ (by decide),y,row.y,bits]
  · rw [w,if_neg (outside hi _ (by decide)),mem,row.head]
  · rw [w,if_neg (outside hi _ (by decide)),mem,row.pad]
  · intro j hj
    rw [w]
    by_cases eq : j = i
    · subst j
      have n1 : slot i ≠ 4096 := (outside hi _ (by decide)).symm
      have n2 : slot i ≠ 4112 := (outside hi _ (by decide)).symm
      rw [if_pos rfl,mem,row.frame _ n1 n2 (fun j hj => (fresh hi hj).symm),x,b,z,
        draw,row.x,row.y,byt,byt,row.byte hi _ (.inl rfl),row.byte hi _ (.inr rfl)]
      rfl
    · rw [if_neg (fresh hi (by omega)),mem,row.saved _ (by omega)]
  · intro a h1 h2 ha
    rw [w,if_neg (ha i (by omega)),mem,row.frame a h1 h2 (fun j hj => ha j (by omega))]

private theorem walk {im : Image} (block : CodeAt im 0x69cc code)
    (hp : s.pc = 0x69cc) (i : Nat) (hi : i ≤ 46) :
    ∃ t k, Steps im s k k t ∧ k = 19 + 19*i + extras s i ∧ Row s t i := by
  induction i with
  | zero =>
    obtain ⟨t,r,d⟩ := begin_loop block hp
    exact ⟨t,19,r,rfl,d⟩
  | succ i ih =>
    obtain ⟨t,k,r,a,d⟩ := ih (by omega)
    obtain ⟨u,j,q,c,g⟩ := step block d hi
    exact ⟨_,_,r.trans q,by rw [extras]; omega,g⟩

/-- Actual registers and saved metadata at the first descending row. -/
structure Ordinary (s t : MachineState) : Prop where
  entry : t.pc = 0x6a8c
  state : t.getReg .x2 = s.getReg .x2
  radix : t.getReg .x3 = 131
  hash : t.getReg .x5 = 0
  pointer : t.getReg .x8 = slot 45
  row : t.getReg .x9 = 45
  input : t.getReg .x10 = 4096
  len : t.getReg .x11 = 64
  result : t.getReg .x12 = 4160
  src : t.getReg .x19 = 0xb8020
  dst : t.getReg .x20 = 0xa8000
  path : t.getReg .x30 = 8192 + 32*46
  width : t.getReg .x23 = 2049#64
  head : t.getMem 4096 = header s
  pad : t.getMem 4112 = 0
  saved : ∀ i, i < 46 → t.getMem (slot i) = item s i
  frame : Frame s t 46

theorem to_ordinary_at {im : Image} (block : CodeAt im 0x69cc code)
    (hp : s.pc = 0x69cc) :
    ∃ t, Steps im s (901+extras s 46) (901+extras s 46) t ∧ Ordinary s t := by
  obtain ⟨u,k,r,cost,row⟩ := walk block hp 46 le_rfl
  have q := run_at block 40 8 start (by decide) u (row.atLoop.trans (if_neg (by decide))) trivial
  have total : k + 8 = 901 + extras s 46 := by omega
  refine ⟨_,(r.trans q).of_eq total total,rfl,row.state,rfl,row.hash,?_,?_,
    row.cur.port,row.len,row.result,rfl,rfl,rfl,row.width,row.head,row.pad,row.saved,row.frame⟩
  · change u.getReg .x8 + 18446744073709551608#64 = _
    rw [row.cur.addr]; rfl
  · change u.getReg .x9 + 18446744073709551615#64 = _
    rw [row.cur.index]; rfl

theorem to_ordinary (hp : s.pc = 0x69cc) :
    ∃ t k, Steps image s k k t ∧ 901 ≤ k ∧ k ≤ 993 ∧ Ordinary s t := by
  obtain ⟨t,path,done⟩ := to_ordinary_at code_at hp
  have := extras_le s 46
  exact ⟨t,_,path,by omega,by omega,done⟩

theorem Ordinary.outside (r : Ordinary s t) (a : Word)
    (lo : a ≠ 4096) (pad : a ≠ 4112) (bound : a.toNat < 5184 ∨ 5552 ≤ a.toNat) :
    t.getMem a = s.getMem a := by
  apply r.frame a lo pad
  intro j hj e
  rw [e,slot_nat hj] at bound
  omega

theorem Ordinary.retry (r : Ordinary s t) (a : Word) (ha : RetryWord a) :
    t.getMem a = s.getMem a := by
  rcases ha with small|high
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact r.outside _ (by decide) (by decide) (by decide)
  · refine r.outside _ ?_ ?_ (.inr (by omega)) <;> rintro rfl <;> exact absurd high (by decide)

theorem Ordinary.keeps (r : Ordinary s t) : Keeps s t := by
  intro a ha
  apply r.retry
  rcases ha with rfl|rfl|high
  · exact .inl (by decide)
  · exact .inl (by decide)
  · exact .inr high

theorem Ordinary.history (r : Ordinary s t) (a : Word) (ha : Bitmap.Region a) :
    t.getMem a = s.getMem a := by
  unfold Bitmap.Region at ha
  refine r.outside _ ?_ ?_ (.inr (by omega)) <;> rintro rfl <;> exact absurd ha (by decide)

#print axioms to_ordinary_at
#print axioms to_ordinary
#print axioms Ordinary.history
#print axioms Ordinary.keeps
end Alias29.U2752.Signer.Scan.Stores.RingMeta
