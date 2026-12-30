import SignLogA5BucketLoop2752
import SignOwnerSeekRoot

/-! First seek on each of the two capped installations.
See SignLogA5FirstOwner2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height Nodes framePtr rowEnd)
open Stores.Owner.Heap (FitsRows beginAt endAt limitAt Active Waiting)
open Stores.Owner.Heap.Seek (AtRoot)
open Stores.Owner.LogRows (caps fits)
open Attached.Route (height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {i j n : ℕ} {a : Word} {cs : List ℕ} {d : Height}

private theorem positiveRows (nodes : Nodes cs i a s) (fit : FitsRows cs i a n)
    (pos : ∀ c ∈ cs, 0 < c) (lo : i ≤ j) (hi : j < 2*n) :
    beginAt s j < limitAt s j := by
  induction cs generalizing i a with
  | nil => rw [FitsRows] at fit; omega
  | cons c cs ih =>
    rw [FitsRows] at fit
    by_cases here : j < 2*i
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
      have eq := (frameInterval nodes fit.2.2.1 (show r < i by omega)).2
      have := pos c (by simp)
      omega
    · rw [Nodes] at nodes
      exact ih nodes.2 fit.2.2.2.2 (fun k hk => pos k (List.mem_cons_of_mem _ hk)) (by omega)

theorem nonrootRoom (start : SearchStart d s t) (lo : 1 < j) (hi : j < 2*d.count) :
    endAt t j < limitAt t j := by
  obtain ⟨_,ready,_⟩ := start.installed
  obtain ⟨w,nodes,prior,_⟩ := ready.allocated
  have fit := fits d
  let tail := 12250 :: 2640 :: 1250 :: (Stores.Owner.capacity d).drop 4
  change Nodes (0 :: tail) 1 0x104000 w at nodes
  change FitsRows (0 :: tail) 1 0x104000 d.count at fit
  rw [Nodes] at nodes
  rw [FitsRows] at fit
  have pos : ∀ c ∈ tail, 0 < c := by cases d <;> simp [tail,Stores.Owner.capacity]
  have room := positiveRows nodes.2 fit.2.2.2.2 pos lo hi
  have width := Stores.Owner.Heap.width d
  have loc := Stores.Owner.Lazy.frame_nat (show j < 128 by omega)
  have off : (8 : Word).toNat = 8 := rfl
  have keep := prior (framePtr j + 8) (by rw [BitVec.toNat_add_of_lt (by omega)]; omega)
  rw [← (ready.inventory.cells j (by omega) hi).count,Nat.mul_zero,Nat.add_zero]
  unfold beginAt TopSeek.first limitAt TopSeek.word
  rw [show alignToDword (BitVec.ofNat 64 8) = 8 from rfl,keep,prior (framePtr j) (by omega)]
  exact room

structure Vacant (d : Height) (s : MachineState) : Prop where
  root : AtRoot d s (fun _ => 0) 0
  room : ∀ j, 1 < j → j < 2*d.count → endAt s j < limitAt s j
  waiting : ∀ j, 1 ≤ j → j < d.count → Waiting s (fun _ => 0) j 0
  spacing : Spacing d s
  heads : HeadRoom s

theorem vacant (start : SearchStart d s t)
    (zero : ∀ j, 1 ≤ j → j < 2*d.count → t.getMem (framePtr j+24) = 0) :
    Vacant d t := by
  obtain ⟨_,ready,_⟩ := start.installed
  have p := ready.packet
  simp only [Stores.Owner.ports,Prod.mk.injEq] at p
  have a := start.ready
  have active : Active d t (fun _ => 0) :=
    ⟨ready.inventory,a.state,a.seek.root,a.seek.pass,
      ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,a.seek.radix⟩⟩
  have wait : ∀ k, 1 ≤ k → k < d.count → Waiting t (fun _ => 0) k 0 := by
    intro k lo hi
    have z := zero k lo (by omega)
    refine ⟨?_,?_,rfl,rfl⟩
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,z]
      rfl
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,z]
      rfl
  exact ⟨⟨⟨active,a.parameters,fun k lo hi _ => .fresh (wait k lo hi)⟩,
    a.seek.pc,a.seek.node,wait 1 le_rfl (by cases d <;> decide)⟩,
    fun _ => nonrootRoom start,wait,initialSpacing start,headRoom start⟩

theorem Front.vacant {x : Paid} {v w u l r : MachineState} {y : ℕ}
    (f : Front x v w y u s l r) : Vacant (height x.p) l ∧ Vacant (height x.p) r :=
  ⟨A5.vacant f.pair.first (fun k lo hi => (f.initial.cursors k lo hi).1),
   A5.vacant f.pair.second (fun k lo hi => (f.initial.cursors k lo hi).2)⟩

#print axioms nonrootRoom
#print axioms vacant
#print axioms Front.vacant
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
