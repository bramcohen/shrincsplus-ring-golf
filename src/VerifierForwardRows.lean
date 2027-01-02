import VerifierForwardStore

/-! The 2,752-byte verifier at PC 6496. Load the quarter nonce and
preserve it while constructing the 46 row records. The recurrence
follows SignStoreRingLoop with the verifier's cap table. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1700000

def header (s : MachineState) := (s.getMem 4320 <<< (8 : Nat)) ||| 231#64
def bits (s : MachineState) : Nat → Word
  | 0 => s.getMem 4360
  | i+1 => bits s i >>> (1 : Nat)
def ownIndex (s : MachineState) : Nat → Word
  | 0 => s.getMem 4368
  | i+1 => reduce (next (ownIndex s i) (bits s i))
def item (s : MachineState) (i : Nat) :=
  packed (s.getMem (slot i)) (ownIndex s (i+1))
    (reduce (next (ownIndex s i) (bits s i) ^^^ 1)) (bits s i &&& 1)
    (s.getByte (capAt i)) (s.getByte (digitAt i))

def Frame (s t : MachineState) (i : Nat) : Prop :=
  ∀ a, a ≠ 4096 → a ≠ 4112 → (∀ j, j < i → a ≠ slot j) → t.getMem a = s.getMem a

structure Row (s t : MachineState) (i : Nat) : Prop where
  atLoop : t.pc = if i < 46 then pc 23 else pc 44
  cur : Cursor t i
  width : t.getReg .x23 = 2049#64
  x : t.getReg .x6 = ownIndex s i
  y : t.getReg .x7 = bits s i
  nonce : t.getReg .x30 = s.getMem 0x3120 <<< (32 : Nat)
  state : t.getReg .x2 = s.getReg .x2
  hash : t.getReg .x5 = 0
  len : t.getReg .x11 = 64
  result : t.getReg .x12 = 4160
  head : t.getMem 4096 = header s
  pad : t.getMem 4112 = 0
  saved : ∀ j, j < i → t.getMem (slot j) = item s j
  frame : Frame s t i

variable {s t u : MachineState} {i j : Nat}

private theorem begin_loop (hp : s.pc = 6496) :
    ∃ t, Steps image s 23 23 t ∧ Row s t 0 := by
  have r := run 0 23 init (by decide) s hp trivial
  refine ⟨_,r,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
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

private theorem step (row : Row s t i) (hi : i < 46) :
    ∃ u j, Steps image t j j u ∧ 19 ≤ j ∧ j ≤ 21 ∧ Row s u (i+1) := by
  obtain ⟨v,k,r,lo,up,e,x,y,b,z,g,f⟩ := positions (row.atLoop.trans (if_pos hi)) row.width
  have cursor : Cursor v i :=
    ⟨(g _ (by decide)).trans row.cur.addr,(g _ (by decide)).trans row.cur.index,
     (g _ (by decide)).trans row.cur.port,(g _ (by decide)).trans row.cur.table,
     (g _ (by decide)).trans row.cur.limit⟩
  obtain ⟨u,q,p,c,m,w⟩ := putRow hi cursor e
  have mem (a) : v.getMem a = t.getMem a := by rw [MachineState.getMem,f]; rfl
  have byt (a) : v.getByte a = t.getByte a := by rw [MachineState.getByte,mem]; rfl
  refine ⟨u,_,r.trans q,by omega,by omega,p,c,
    (m _ (by decide)).trans ((g _ (by decide)).trans row.width),?_,?_,
    (m _ (by decide)).trans ((g _ (by decide)).trans row.nonce),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.state),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.hash),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.len),
    (m _ (by decide)).trans ((g _ (by decide)).trans row.result),?_,?_,?_,?_⟩
  · rw [m _ (by decide),x,draw,row.x,row.y,ownIndex]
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

/-- Any prefix of the 46-record pass. Each iteration has exactly 19
ordinary instructions plus one for each conditional subtraction. -/
theorem walk (hp : s.pc = 6496) (i : Nat) (hi : i ≤ 46) :
    ∃ t k, Steps image s k k t ∧ 23 + 19*i ≤ k ∧ k ≤ 23 + 21*i ∧ Row s t i := by
  induction i with
  | zero =>
    obtain ⟨t,r,d⟩ := begin_loop hp
    exact ⟨t,23,r,le_rfl,le_rfl,d⟩
  | succ i ih =>
    obtain ⟨t,k,r,a,b,d⟩ := ih (by omega)
    obtain ⟨u,j,q,c,e,g⟩ := step d hi
    exact ⟨_,_,r.trans q,by omega,by omega,g⟩

end Alias29.U2752.Verifier.Forward
