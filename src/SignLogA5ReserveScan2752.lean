import SignLogA5RootStart2752
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory Update bump beginAt endAt limitAt)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Stores.Owner.Heap (width)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f (k+1)

theorem totalEq (eq : ∀ i, 1 ≤ i → i ≤ n → g i = f i) : total g n = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,eq _ (by omega) le_rfl,ih (fun i lo hi => eq i lo (by omega))]

theorem totalChange (lo : 1 ≤ j) (hi : j ≤ n)
    (eq : ∀ i, 1 ≤ i → i ≤ n → i ≠ j → g i = f i) :
    total g n + f j = total f n + g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,total]
    by_cases here : n+1 = j
    · subst j
      have pre : total g n = total f n :=
        totalEq (fun i a b => eq i a (by omega) (by omega))
      omega
    · have pre := ih (by omega) (fun i a b => eq i a (by omega))
      rw [eq _ (by omega) le_rfl here]
      omega

def charge (i z : ℕ) := if i < 4 then 3400*z else 700*z+6*(z*z)
def price (i z : ℕ) := if i < 4 then 3400 else 706+12*z
def capacity (s : MachineState) (i : ℕ) := (limitAt s i - beginAt s i)/32
def unused (s : MachineState) (c : ℕ → ℕ) (i : ℕ) := charge i (capacity s i) - charge i (c i)
def funds (h : Height) (s : MachineState) (c : ℕ → ℕ) := total (unused s c) (2*h.count-1)

theorem chargeStep (i z : ℕ) : charge i (z+1) = charge i z + price i z := by
  unfold charge price
  split
  · omega
  · rw [Nat.add_mul,Nat.mul_add z z 1,Nat.one_mul,Nat.mul_one]
    omega

theorem chargeMono (i : ℕ) (le : k ≤ n) : charge i k ≤ charge i n := by
  unfold charge
  have := Nat.mul_le_mul le le
  split <;> omega

theorem available (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) : c j + 1 ≤ capacity s j := by
  have b := inv.cells j lo hi
  have := b.count
  have := b.room room
  unfold capacity
  omega

theorem capKeep (a : Update s u j m) (hi : i < 128) : capacity u i = capacity s i := by
  have lim : limitAt u i = limitAt s i := congrArg BitVec.toNat (a.field hi 8 (.inl rfl))
  rw [capacity,capacity,lim,beginAt,beginAt,a.first hi]

theorem fundsSame (a : Update s u j m) (h : Height) (c : ℕ → ℕ) : funds h u c = funds h s c := by
  have := width h
  apply totalEq
  intro i lo hi
  rw [unused,unused,capKeep a (by omega)]

theorem fundsDebit (inv : Inventory h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (room : endAt s j < limitAt s j) (a : Update s u j 1) :
    funds h u (bump c j 1) + price j (c j) = funds h s c := by
  rw [fundsSame a]
  have delta : unused s (bump c j 1) j + price j (c j) = unused s c j := by
    have amount := chargeMono j (available inv lo hi room)
    rw [chargeStep] at amount
    rw [unused,unused,bump,if_pos rfl,chargeStep]
    omega
  have step := totalChange (g := unused s (bump c j 1)) (f := unused s c)
    (n := 2*h.count-1) lo (by omega) (by intro i _ _ ne; rw [unused,unused,bump,if_neg ne])
  unfold funds
  omega

end Reserve
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (beginAt limitAt)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}

open Stores.Owner (Nodes)
open Stores.Owner.Heap (FitsRows)
open Stores.Owner.LogRows (caps fits)

def scheduled : List ℕ → ℕ → ℕ
  | [],_ => 0
  | z::zs,i => i*charge i z + scheduled zs (2*i)

def stop : List ℕ → ℕ → ℕ
  | [],i => i
  | _::zs,i => stop zs (2*i)

theorem block (lo : 1 ≤ i) (same : ∀ k < i, f (i+k) = n) :
    total f (2*i-1) = total f (i-1) + i*n := by
  have chunk (k : ℕ) (le : k ≤ i) : total f (i-1+k) = total f (i-1) + k*n := by
    induction k with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]
    | succ k ih =>
      rw [show i-1+(k+1) = i-1+k+1 by omega,total,ih (by omega),
        show i-1+k+1 = i+k by omega,same _ le,Nat.succ_mul,Nat.add_assoc]
  rw [show 2*i-1 = i-1+i by omega,chunk i le_rfl]

theorem rows {zs : List ℕ} {a : Word} (nodes : Nodes zs i a s)
    (fit : FitsRows zs i a n) (lo : 1 ≤ i) (ne : i ≠ 3) :
    total (unused s (fun _ => 0)) (stop zs i - 1) =
      total (unused s (fun _ => 0)) (i-1) + scheduled zs i := by
  induction zs generalizing i a with
  | nil => rw [stop,scheduled,Nat.add_zero]
  | cons z zs ih =>
    rw [FitsRows] at fit
    have same (k : ℕ) (lt : k < i) : unused s (fun _ => 0) (i+k) = charge i z := by
      have eq := (frameInterval nodes fit.2.2.1 lt).2
      have cap : capacity s (i+k) = z := by unfold capacity; omega
      rw [unused,cap]
    rw [Nodes] at nodes
    rw [stop,ih nodes.2 fit.2.2.2.2 (by omega) (by omega),block lo same,scheduled,Nat.add_assoc]

theorem allocated (nodes : Nodes (caps h) 1 0x104000 s) :
    funds h s (fun _ => 0) ≤ 383289376 := by
  have endAtRow : stop (caps h) 1 = 2*h.count := by cases h <;> rfl
  have bound : scheduled (caps h) 1 ≤ 383289376 := by cases h <;> decide
  rw [funds,← endAtRow,rows nodes (fits h) le_rfl (by decide)]
  exact (Nat.zero_add _).le.trans bound

theorem initial (a : SearchStart h s t) : funds h t (fun _ => 0) ≤ 383289376 := by
  obtain ⟨_,ready,_⟩ := a.installed
  obtain ⟨u,nodes,prior,_⟩ := ready.allocated
  have eq : funds h t (fun _ => 0) = funds h u (fun _ => 0) := by
    apply totalEq
    intro i lo hi
    have := width h
    have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat (show i < 128 by omega)
    have first : beginAt t i = beginAt u i := by
      rw [beginAt,beginAt,TopSeek.first,TopSeek.first,prior _ (by omega)]
    have lim : limitAt t i = limitAt u i := by
      have off : (8 : Word).toNat = 8 := rfl
      have keep := prior (framePtr i+8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
      unfold limitAt TopSeek.word
      rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep]
    rw [unused,unused,capacity,capacity,first,lim]
  rw [eq]
  exact allocated nodes

end Reserve
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update Drawn)
open Signer.OwnerTip (small)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}
open Stores.Owner.Lazy (peer count)
variable {A : ℕ → ℕ}

def suffix (n k : ℕ) := 50+4*(count n-k)

def owed (A : ℕ → ℕ) (s : MachineState) (i : ℕ) :=
  let ptr := word s (framePtr i) 28
  let n := (word s (framePtr i) 24).toNat
  if i = 1 ∨ ptr = 0 then 0 else suffix n ((ptr.toNat-A (peer i n))/32)

def saved (h : Height) (A : ℕ → ℕ) (s : MachineState) := total (owed A s) (h.count-1)

theorem idle (A : ℕ → ℕ) (zero : word s (framePtr i) 28 = 0) : owed A s i = 0 := by
  simp [owed,zero]

theorem cursorNat (l : Layout h A c s) (lo : 1 ≤ j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k) :
    (word s (framePtr j) 28).toNat = A (peer j n)+32*k ∧ word s (framePtr j) 28 ≠ 0 := by
  have low : 1 ≤ peer j n := by unfold peer; omega
  have high : peer j n < 2*h.count := by unfold peer; omega
  have b := l.inv.cells _ low high
  have room := b.size.trans b.high
  have cnt := b.count
  have first := b.low
  have base := l.start _ low high
  have len := draw.otherCount
  have addr : (word s (framePtr j) 28).toNat = A (peer j n)+32*k := by
    rw [a.cursor,small (by omega)]
  refine ⟨addr,?_⟩
  intro zero
  rw [zero] at addr
  change 0 = _ at addr
  omega

theorem paused (l : Layout h A c s) (lo : 1 < j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k) :
    owed A s j = suffix n k := by
  obtain ⟨addr,nz⟩ := cursorNat l lo.le hi draw seen a
  unfold owed
  dsimp only
  rw [if_neg (by simp [nz,show j ≠ 1 by omega]),a.step,addr,
    show (A (peer j n)+32*k-A (peer j n))/32 = k by omega]

theorem other (A : ℕ → ℕ) (a : Update s t j d) (hi : i < 128) (ne : i ≠ j) :
    owed A t i = owed A s i := by
  unfold owed word
  rw [show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,
    show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,a.untouched hi (Ne.symm ne)]

theorem savedChange (l : Update s t j d) (lo : 1 ≤ j) (hi : j < h.count) (A : ℕ → ℕ) :
    saved h A t + owed A s j = saved h A s + owed A t j := by
  have := width h
  exact totalChange lo (by omega : j ≤ h.count-1) (fun i _ lt ne => other A l (by omega) ne)

theorem savedLeaf (l : Update s t j d) (hi : h.count ≤ j) (A : ℕ → ℕ) :
    saved h A t = saved h A s := by
  have := width h
  exact totalEq (fun i _ lt => other A l (by omega) (by omega))

theorem savedRoot (l : Update s t 1 d) (h : Height) (A : ℕ → ℕ) :
    saved h A t = saved h A s := by
  have size : 3 < h.count := by cases h <;> decide
  simpa [owed] using savedChange l le_rfl (by omega : 1 < h.count) A

theorem savedZero (h : Height) (A : ℕ → ℕ)
    (zero : ∀ i, 1 ≤ i → i < h.count → word s (framePtr i) 28 = 0) :
    saved h A s = 0 := by
  have eq : total (owed A s) (h.count-1) = total (fun _ => 0) (h.count-1) :=
    totalEq (fun i lo hi => idle A (zero i lo (by omega)))
  rw [saved,eq]
  generalize h.count-1 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [total,ih]

end Reserve
end
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Inventory Update bump endAt limitAt)
open Cache (Slot)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Stores.Owner.Heap (width)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}
open Stores.Owner.Lazy (source count)
open Stores.Owner.Heap (Waiting)
variable {A : ℕ → ℕ} {L M : Finset (Slot h)}

def descent (j : ℕ) :=
  if j < 2 then 108 else if j < 4 then 90 else if j < 8 then 72 else
  if j < 16 then 54 else if j < 32 then 36 else if j < 64 then 18 else 0

theorem descentBound (j : ℕ) : descent j ≤ 108 := by
  unfold descent
  repeat' first | split | decide

theorem descentStep (lo : 1 ≤ j) (hi : j < h.count) (n : ℕ) :
    descent (source j n) + 18 = descent j := by
  have := width h
  unfold descent source
  repeat' first | omega | split

def rank (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j : ℕ) :=
  funds h s c + saved h A s + descent j + Cache.credit L + 84845

theorem floor (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j : ℕ) :
    84845 ≤ rank A c L s j := Nat.le_add_left _ _

theorem rankSame (a : Update s t 1 0) (A c : ℕ → ℕ) (L : Finset (Slot h)) (j : ℕ) :
    rank A c L t j = rank A c L s j := by
  rw [rank,rank,fundsSame a,savedRoot a]

theorem rankDescend (a : Update s t 1 0) (lo : 1 ≤ j) (hi : j < h.count)
    (A c : ℕ → ℕ) (L : Finset (Slot h)) (n : ℕ) :
    rank A c L t (source j n) + (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests j+12) ≤ rank A c L s j := by
  rw [rankSame a]
  have := descentStep lo hi n
  unfold rank Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.tests
  split <;> omega

theorem initialRank (start : SearchStart h s t) (vac : Vacant h t) (A : ℕ → ℕ) :
    rank A (fun _ => 0) (∅ : Finset (Slot h)) t 1 + 40*1150000 ≤ 430570489 := by
  have cost := initial start
  have clear := savedZero h A (s := t) (fun i lo hi => (vac.waiting i lo hi).cursor)
  have cache : Cache.credit (∅ : Finset (Slot h)) = 267*4480 := by simp [Cache.credit]
  rw [rank,clear,cache]
  have := descentBound 1
  omega

theorem supplyCost (a : Waiting s c i n) (src : j = source i n) :
    suffix n 0 ≤ 54+4*c j := by
  rw [src,a.fromCount]
  unfold suffix count
  omega

theorem rankTip (lo : h.count ≤ j) (hi : j < 2*h.count)
    (inv : Inventory h s c) (room : endAt s j < limitAt s j)
    (a : Waiting s c i n) (src : j = source i n) (move : Update s t j 1)
    (cost : m + Cache.credit M ≤ 264 + 7*c j + Cache.credit L) (A : ℕ → ℕ) :
    rank A (bump c j 1) M t i + suffix n 0 + (6+m) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  have paid := fundsDebit inv (by omega) hi room move
  rw [price,if_neg (by omega)] at paid
  have := supplyCost a src
  have := descentBound i
  unfold rank
  rw [savedLeaf move lo]
  omega

end Reserve
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Update bump Drawn)
open Cache (Slot)
open WordMem
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

namespace Reserve
variable {f g c : ℕ → ℕ} {m d : ℕ}
open Stores.Owner.Lazy (count)
variable {A : ℕ → ℕ} {L : Finset (Slot h)} {r B : ℕ}

def ScanBalance (A c : ℕ → ℕ) (L : Finset (Slot h)) (s : MachineState) (j n k B : ℕ) :=
  B + owed A s j = rank A c L s j + suffix n k

theorem freshBalance (A c : ℕ → ℕ) (L : Finset (Slot h)) (n : ℕ)
    (zero : word s (framePtr j) 28 = 0) :
    ScanBalance A c L s j n 0 (rank A c L s j + suffix n 0) := by
  rw [ScanBalance,idle A zero,Nat.add_zero]

theorem pausedBalance (l : Layout h A c s) (lo : 1 < j) (hi : j < h.count)
    (draw : Drawn c j n) (seen : k ≤ count n) (a : Paused A s j n k)
    (L : Finset (Slot h)) : ScanBalance A c L s j n k (rank A c L s j) := by
  rw [ScanBalance,paused l lo hi draw seen a]

theorem ScanBalance.after (pay : ScanBalance A c L s j n k B) (a : Update s u j 0)
    (lo : 1 < j) (hi : j < h.count) :
    B + owed A u j = rank A c L u j + suffix n k := by
  have delta := savedChange a lo.le hi A
  unfold ScanBalance rank at pay
  rw [rank,fundsSame a]
  omega

theorem ScanBalance.empty (pay : ScanBalance A c L s j n k B)
    (lo : 1 < j) (hi : j < h.count) (a : Update s u j 0)
    (zero : word u (framePtr j) 28 = 0) :
    rank A c L u j + (28 + Deep.price n k none) ≤ B := by
  have eq := pay.after a lo hi
  rw [idle A zero,suffix] at eq
  rw [Deep.price]
  omega

theorem ScanBalance.hit (pay : ScanBalance A c L s j n k B)
    (lo : 1 < j) (hi : j < h.count) (a : Update s u j 0)
    (l : Layout h A c u) (draw : Drawn c j n)
    (row : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n (k+r+1)) (ptr : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n (k+r+1)) :
    (rank A c L u j - 40) + (28 + Deep.price n k (some r)) ≤ B := by
  have eq := pay.after a lo hi
  have seen := row.seen
  have cost := floor A c L u j
  rw [paused l lo hi draw seen (pauseRow l hi draw row ptr),suffix,suffix] at eq
  rw [Deep.price]
  omega

theorem sameOwed (l : Layout h A c s) (next : Layout h A (bump c j 1) u)
    (lo : 1 < j) (hi : j < h.count) (draw : Drawn c j n)
    (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (ptr : word s (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner s j n k)
    (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row u j n k) (saved : word u (framePtr j) 28 = Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.partner u j n k) :
    owed A u j = owed A s j := by
  have d := drawnBump lo draw
  rw [paused l lo hi draw a.seen (pauseRow l hi draw a ptr),
    paused next lo hi d b.seen (pauseRow next hi d b saved)]

end Reserve
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
