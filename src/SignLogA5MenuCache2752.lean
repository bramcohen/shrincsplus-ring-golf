import SignLogA5MenuSlots2752

/-! Cache flags are exact. Installed roots agree and each capture mark has its own bound.
See SignLogA5MenuCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuChain (Triple load Done)
open Alias29.U2752.LogCap.OwnerPass (offerFrame)
open Stores.OwnerOffer (Outside)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {d : Height} {x y : Slot d} {L M : Finset (Slot d)} {s t u v : MachineState}

def Hot (s : MachineState) (x : Slot d) := s.getMem (addrOf x+56) ≠ 0

def Meta (L : Finset (Slot d)) (x : Slot d) (a b : Word) : Prop :=
  (x.2.val < 20 → extractWord32 b 0 = extractWord32 a 0 ∧ (extractWord32 a 0).toNat < 5) ∧
  (20 ≤ x.2.val → ∀ j : Bool, ∃ y ∈ L, y.2.val < 20 ∧
    (extractWord32 a (if j then 1 else 0)).zeroExtend 64 = addrOf y ∧
    (extractWord32 b (if j then 1 else 0)).zeroExtend 64 = addrOf y)

theorem Meta.mono {a b : Word} (meta : Meta L x a b) (sub : L ⊆ M) : Meta M x a b := by
  refine ⟨meta.1,?_⟩
  intro half j
  obtain ⟨z,hz,rest⟩ := meta.2 half j
  exact ⟨z,sub hz,rest⟩

structure Payload (L : Finset (Slot d)) (x : Slot d) (s t : MachineState) : Prop where
  root : load t (addrOf x) = load s (addrOf x)
  otherSmall : Small (load t (addrOf x+24))
  small : Small (load s (addrOf x+24))
  meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))

structure Paired (L : Finset (Slot d)) (s t : MachineState) : Prop where
  left : ∀ x, Hot s x ↔ x ∈ L
  right : ∀ x, Hot t x ↔ x ∈ L
  live : ∀ x ∈ L, Payload L x s t

theorem empty (l : ∀ o, o < d.count → Stores.Menu.Clear o s)
    (r : ∀ o, o < d.count → Stores.Menu.Clear o t) : Paired (d := d) ∅ s t := by
  have cold {w : MachineState} (h : ∀ o, o < d.count → Stores.Menu.Clear o w) (z : Slot d) :
      ¬ Hot w z := by
    intro hit
    exact hit (h z.1.val z.1.isLt z.2.val (by omega))
  exact ⟨fun z => iff_of_false (cold l z) (by simp),
    fun z => iff_of_false (cold r z) (by simp),fun z hz => by simp at hz⟩

def Unchanged (s t : MachineState) (x : Slot d) :=
  ∀ k : Word, k.toNat < 64 → t.getMem (addrOf x+k) = s.getMem (addrOf x+k)

theorem Unchanged.root (a : Unchanged s t x) : load t (addrOf x) = load s (addrOf x) := by
  have first := a 0 (by decide)
  rw [BitVec.add_zero] at first
  rw [load,load,first,a 8 (by decide),a 16 (by decide)]

theorem Unchanged.mark (a : Unchanged s t x) :
    load t (addrOf x+24) = load s (addrOf x+24) := by
  simp only [load,BitVec.add_assoc]
  rw [a 24 (by decide),a (24+8) (by decide),a (24+16) (by decide)]

theorem Payload.move (p : Payload L x s t) (sub : L ⊆ M)
    (l : Unchanged s u x) (r : Unchanged t v x) : Payload M x u v := by
  refine ⟨r.root.trans (p.root.trans l.root.symm),by rw [r.mark]; exact p.otherSmall,
    by rw [l.mark]; exact p.small,?_⟩
  rw [l 48 (by decide),r 48 (by decide)]
  exact p.meta.mono sub

structure Keep (L : Finset (Slot d)) (s t : MachineState) : Prop where
  flags : ∀ x : Slot d, t.getMem (addrOf x+56) = s.getMem (addrOf x+56)
  body : ∀ x ∈ L, Unchanged s t x

theorem Keep.region (L : Finset (Slot d)) (f : ∀ a : Word, 0x80000 ≤ a.toNat →
    a.toNat < 0x100000 → t.getMem a = s.getMem a) : Keep L s t := by
  have all (z : Slot d) : Unchanged s t z := by
    intro k hk
    have := span z
    apply f <;> rw [offset z k hk] <;> omega
  exact ⟨fun z => all z 56 (by decide),fun z _ => all z⟩

theorem Keep.offer (L : Finset (Slot d)) (f : offerFrame s t) : Keep L s t := by
  apply Keep.region
  intro a lo hi
  refine f a ⟨by unfold Outside; omega,by omega,by omega,?_⟩ ?_ <;>
    rintro rfl <;> exact absurd lo (by decide)

theorem Keep.heap (L : Finset (Slot d)) (f : HeapOnly s t) : Keep L s t :=
  Keep.region L (fun q _ hi => f q (.inl (by omega)))

theorem Keep.coldStore (cold : x ∉ L)
    (f : ∀ a, a ≠ addrOf x+48 → t.getMem a = s.getMem a) : Keep L s t := by
  have off (z : Slot d) (ne : z ≠ x) : Unchanged s t z := by
    intro k hk
    apply f
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [offset z k hk,offset x 48 (by decide),show (48 : Word).toNat = 48 by rfl] at h
    have := apart ne
    omega
  refine ⟨?_,fun z hz => off z (by rintro rfl; contradiction)⟩
  intro z
  by_cases ne : z = x
  · subst z
    apply f
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [offset x 56 (by decide),offset x 48 (by decide),
      show (56 : Word).toNat = 56 by rfl,show (48 : Word).toNat = 48 by rfl] at h
    omega
  · exact off z ne 56 (by decide)

theorem Paired.move (p : Paired L s t) (l : Keep L s u) (r : Keep L t v) : Paired L u v :=
  ⟨fun z => by rw [Hot,l.flags]; exact p.left z,fun z => by rw [Hot,r.flags]; exact p.right z,
   fun z hz => (p.live z hz).move (fun _ h => h) (l.body z hz) (r.body z hz)⟩

variable {hdr : Word} {pair : Triple × Triple}

private theorem outside (out : Done s u hdr (addrOf x) pair) (ne : y ≠ x) :
    Unchanged s u y := by
  intro k hk
  have hi := offset y k hk
  have := span y
  have sep := apart ne
  exact out.frame _ (.inr (by omega)) (by omega)

private theorem newFlags (flags : ∀ z, Hot s z ↔ z ∈ L)
    (out : Done s u hdr (addrOf x) pair) (z : Slot d) : Hot u z ↔ z ∈ insert x L := by
  by_cases eq : z = x
  · subst z
    exact iff_of_true (by rw [Hot,out.flag]; decide) (Finset.mem_insert_self _ _)
  · rw [Finset.mem_insert,or_iff_right eq,Hot,outside out eq 56 (by decide)]
    exact flags z

theorem Paired.fillAcross {other : Triple × Triple} (p : Paired L s t) (cold : x ∉ L)
    (l : Done s u hdr (addrOf x) pair) (r : Done t v hdr (addrOf x) other)
    (eq : other.1 = pair.1) (small : Small pair.2) (bound : Small other.2)
    (meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))) :
    Paired (insert x L) u v ∧ credit (insert x L) + 267 = credit L := by
  have sub : L ⊆ insert x L := fun _ h => Finset.mem_insert.mpr (.inr h)
  refine ⟨⟨newFlags p.left l,newFlags p.right r,?_⟩,consume cold⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|used
  · refine ⟨r.root.trans (eq.trans l.root.symm),by rw [r.mark]; exact bound,
      by rw [l.mark]; exact small,?_⟩
    rw [l.links,r.links]
    exact meta.mono sub
  · have ne : z ≠ x := by rintro rfl; contradiction
    exact (p.live z used).move sub (outside l ne) (outside r ne)

theorem Paired.fill (p : Paired L s t) (cold : x ∉ L)
    (l : Done s u hdr (addrOf x) pair) (r : Done t v hdr (addrOf x) pair)
    (small : Small pair.2)
    (meta : Meta L x (s.getMem (addrOf x+48)) (t.getMem (addrOf x+48))) :
    Paired (insert x L) u v ∧ credit (insert x L) + 267 = credit L :=
  p.fillAcross cold l r rfl small small meta

#print axioms Paired.fillAcross
#print axioms Meta.mono
#print axioms empty
#print axioms Unchanged.root
#print axioms Unchanged.mark
#print axioms Payload.move
#print axioms Keep.region
#print axioms Keep.offer
#print axioms Keep.heap
#print axioms Keep.coldStore
#print axioms Paired.move
#print axioms Paired.fill
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
