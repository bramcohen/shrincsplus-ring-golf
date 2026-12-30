import SignLogCapRootRun2752

/-! See docs/reduction/SignLogRootBuckets2752.md, "Proof". The root index
and the indexed Append helper of the HT2 engine: a bucket chain of the
root index is a chain the helper walks, and an accepted append of a new
record at the end of that chain keeps the root index's bucket form. -/
namespace Alias29.U2752.LogCap.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (accessValid_of_nat)
open Signer.Scan.Attached (Layer)
open LowerFrames (addr w base addr_nat)
open LogHeap (lists capacity modulus limit)
open TopSeek (word)
open Tree (used demand cursor slot)
open Geom (listNat)
set_option autoImplicit false

variable {s t : MachineState} {j : Nat}

/-- The last link address of a chain from a: the head itself when empty,
otherwise the +28 link of the last record. -/
def endA (j : Nat) : Word → List Nat → Word
  | a, [] => a
  | _, i :: is => endA j (slot .ht2 j i + 28) is

theorem slot_toNat (hj : j < 1984) {i : Nat} (hi : i ≤ capacity .ht2 j) :
    (slot .ht2 j i).toNat = listNat .ht2 j + 32 * i := Geom.slot_nat .ht2 hj hi

theorem slot_mod (hj : j < 1984) {i : Nat} (hi : i ≤ capacity .ht2 j) :
    (slot .ht2 j i).toNat % 8 = 0 := by
  rw [slot_toNat hj hi]; have := View.listNat_mod .ht2 j; omega

theorem next_ptr (hj : j < 1984) {i : Nat} (hi : i ≤ capacity .ht2 j) :
    next s (slot .ht2 j i) = LogHeads.Append.pointer s (slot .ht2 j i + 28) := by
  unfold next LogHeads.Append.pointer
  rw [TopSeek.word_eq_getWord32 (slot_mod hj hi)]; rfl

theorem node (hj : j < 1984) {i : Nat} (hi : i < capacity .ht2 j) :
    LogHeads.Append.Node (slot .ht2 j i) := by
  have n := slot_toNat hj (Nat.le_of_lt hi)
  have h := Geom.listNat_high .ht2 hj
  have lo := Geom.listNat_low .ht2 j
  have m := View.listNat_mod .ht2 j
  have sp := View.span_slot hj hi (n := 32) (by decide)
  refine ⟨fun e => ?_, ?_, CapEngine.span8 sp 8 (by decide) (by decide),
    sp.load 28 (by decide) (by decide)⟩
  · have := congrArg BitVec.toNat e; rw [n] at this; simp at this; omega
  · apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> rw [n] <;> omega

/-- A linked list of records below capacity is a chain the helper walks. -/
theorem chain_of_linked (hj : j < 1984) :
    ∀ (is : List Nat) (a x : Word), (∀ i ∈ is, i < capacity .ht2 j) →
      accessValid a 4 = true → LogHeads.Append.pointer s a = x → Linked .ht2 s j x is →
      LogHeads.Append.Chain s a (is.map (slot .ht2 j)) (endA j a is)
  | [], a, x, _, v, p, lk => .nil v (p.trans lk)
  | i :: is, a, x, hc, v, p, lk => by
    obtain ⟨e, rest⟩ := lk
    have hi := hc i (List.mem_cons_self ..)
    refine .cons v (p.trans e) (node hj hi) ?_
    exact chain_of_linked hj is _ _ (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      ((View.span_slot hj hi (n := 32) (by decide)).load 28 (by decide) (by decide))
      (next_ptr hj (Nat.le_of_lt hi)).symm rest

#print axioms chain_of_linked

/-! ### The one-chain update -/

local notation "P" => LogHeads.Append.pointer

/-- The address of the head word of bucket b of frame j. -/
def hd (j b : Nat) : Word := limit .ht2 j (lists .ht2 j) + BitVec.ofNat 64 (4*b)

theorem head_ptr (hj : j < 1984) (b : Nat) : headAt .ht2 s j b = P s (hd j b) := by
  unfold headAt LogHeads.Append.pointer hd
  have ln := Geom.limit_nat .ht2 hj
  have m := View.listNat_mod .ht2 j
  rw [TopSeek.word_eq_getWord32 (by rw [ln]; omega)]

theorem endA_cases (j : Nat) : ∀ (is : List Nat) (a : Word),
    (endA j a is = a ∧ is = []) ∨ ∃ k ∈ is, endA j a is = slot .ht2 j k + 28
  | [], a => Or.inl ⟨rfl, rfl⟩
  | i :: is, a => by
    rcases endA_cases j is (slot .ht2 j i + 28) with ⟨e, rfl⟩ | ⟨k, hk, e⟩
    · exact Or.inr ⟨i, List.mem_cons_self .., e⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, e⟩

theorem linked_frame : ∀ (is : List Nat) (x : Word), Linked .ht2 s j x is →
    (∀ i ∈ is, next t (slot .ht2 j i) = next s (slot .ht2 j i)) → Linked .ht2 t j x is
  | [], _, lk, _ => lk
  | i :: is, _, ⟨e, rest⟩, hn => ⟨e, by
      rw [hn i (List.mem_cons_self ..)]
      exact linked_frame is _ rest (fun k hk => hn k (List.mem_cons_of_mem _ hk))⟩

theorem link_inj (hj : j < 1984) {i k : Nat} (hi : i < capacity .ht2 j) (hk : k < capacity .ht2 j)
    (e : slot .ht2 j i + 28 = slot .ht2 j k + 28) : i = k := by
  have h := Geom.listNat_high .ht2 hj
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, slot_toNat hj (Nat.le_of_lt hi), slot_toNat hj (Nat.le_of_lt hk),
    show (28 : Word).toNat = 28 from rfl] at this
  omega

/-- Appending record n at the end of a chain from address a. -/
theorem linked_snoc (hj : j < 1984) {n : Nat} :
    ∀ (is : List Nat) (a : Word), Linked .ht2 s j (P s a) is → (∀ i ∈ is, i < capacity .ht2 j) →
      is.Nodup → (∀ k ∈ is, a ≠ slot .ht2 j k + 28) →
      (a ≠ endA j a is → P t a = P s a) →
      (∀ i ∈ is, slot .ht2 j i + 28 ≠ endA j a is → next t (slot .ht2 j i) = next s (slot .ht2 j i)) →
      P t (endA j a is) = slot .ht2 j n → next t (slot .ht2 j n) = 0 →
      Linked .ht2 t j (P t a) (is ++ [n])
  | [], a, _, _, _, _, _, _, hE, hZ => ⟨hE, hZ⟩
  | i :: is, a, ⟨e, rest⟩, hc, nd, hdist, hA, hN, hE, hZ => by
    have hi := hc i (List.mem_cons_self ..)
    have ne : a ≠ endA j a (i :: is) := by
      rcases endA_cases j (i :: is) a with ⟨_, h⟩ | ⟨k, hk, ek⟩
      · exact absurd h (List.cons_ne_nil _ _)
      · rw [ek]; exact hdist k hk
    rw [List.nodup_cons] at nd
    have hc' : ∀ k ∈ is, k < capacity .ht2 j := fun k hk => hc k (List.mem_cons_of_mem _ hk)
    refine ⟨(hA ne).trans e, ?_⟩
    rw [next_ptr hj (Nat.le_of_lt hi)]
    refine linked_snoc hj is _ (by rw [← next_ptr hj (Nat.le_of_lt hi)]; exact rest) hc' nd.2
      (fun k hk eq => nd.1 (by rw [link_inj hj hi (hc' k hk) eq]; exact hk)) (fun h => ?_)
      (fun k hk h => hN k (List.mem_cons_of_mem _ hk) h) hE hZ
    rw [← next_ptr hj (Nat.le_of_lt hi), ← next_ptr hj (Nat.le_of_lt hi)]
    exact hN i (List.mem_cons_self ..) h

#print axioms linked_snoc

theorem hd_nat (hj : j = 2 ∨ j = 3) {b : Nat} (hb : b < modulus .ht2 1) :
    (hd j b).toNat = listNat .ht2 j + 32 * capacity .ht2 j + 4 * b := by
  have hj' : j < 1984 := by omega
  have ln := Geom.limit_nat .ht2 hj'
  have h := Geom.listNat_high .ht2 hj'
  obtain ⟨m1, m2⟩ := mod_small .ht2 j hj
  unfold hd
  rw [BitVec.toNat_add, ln, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4*b) (by omega)]
  omega

theorem hd_ne_link (hj : j = 2 ∨ j = 3) {b k : Nat} (hb : b < modulus .ht2 1)
    (hk : k < capacity .ht2 j) : hd j b ≠ slot .ht2 j k + 28 := by
  have hj' : j < 1984 := by omega
  have h := Geom.listNat_high .ht2 hj'
  intro e
  have := congrArg BitVec.toNat e
  rw [hd_nat hj hb, BitVec.toNat_add, slot_toNat hj' (Nat.le_of_lt hk),
    show (28 : Word).toNat = 28 from rfl] at this
  omega

theorem hd_inj (hj : j = 2 ∨ j = 3) {b b' : Nat} (hb : b < modulus .ht2 1) (hb' : b' < modulus .ht2 1)
    (e : hd j b' = hd j b) : b' = b := by
  have := congrArg BitVec.toNat e
  rw [hd_nat hj hb, hd_nat hj hb'] at this
  omega

theorem mem_chainIdx {b i : Nat} (h : i ∈ chainIdx .ht2 s j b) :
    i < used .ht2 s j ∧ label s (slot .ht2 j i) = b := by
  unfold chainIdx at h
  rw [List.mem_filter, List.mem_range, beq_iff_eq] at h
  exact h

theorem chainIdx_nodup {b : Nat} : (chainIdx .ht2 s j b).Nodup :=
  (List.nodup_range).filter _

theorem chainIdx_succ {n b : Nat} (U : used .ht2 t j = n + 1) (hn : used .ht2 s j = n)
    (old : ∀ i < n, label t (slot .ht2 j i) = label s (slot .ht2 j i)) :
    chainIdx .ht2 t j b = chainIdx .ht2 s j b ++
      (if label t (slot .ht2 j n) = b then [n] else []) := by
  unfold chainIdx
  rw [U, hn, List.range_succ, List.filter_append]
  congr 1
  · apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [old i hi]
  · by_cases e : label t (slot .ht2 j n) = b <;> simp [e]

/-- The one-chain update: an append of record n = used at the end of the
chain of its label b keeps the bucket form. -/
theorem Buckets.append (hj : j = 2 ∨ j = 3) (bk : Buckets .ht2 s j)
    (room : used .ht2 s j + 1 ≤ capacity .ht2 j) {b : Nat} (hb : b < modulus .ht2 1)
    (U : used .ht2 t j = used .ht2 s j + 1)
    (L : label t (slot .ht2 j (used .ht2 s j)) = b)
    (N : next t (slot .ht2 j (used .ht2 s j)) = 0)
    (old : ∀ i < used .ht2 s j, label t (slot .ht2 j i) = label s (slot .ht2 j i))
    (fN : ∀ i < used .ht2 s j, slot .ht2 j i + 28 ≠ endA j (hd j b) (chainIdx .ht2 s j b) →
      next t (slot .ht2 j i) = next s (slot .ht2 j i))
    (fH : ∀ b' < modulus .ht2 1, hd j b' ≠ endA j (hd j b) (chainIdx .ht2 s j b) →
      P t (hd j b') = P s (hd j b'))
    (E : P t (endA j (hd j b) (chainIdx .ht2 s j b)) = slot .ht2 j (used .ht2 s j)) :
    Buckets .ht2 t j := by
  have hj' : j < 1984 := by omega
  have cs : ∀ b', chainIdx .ht2 t j b' = chainIdx .ht2 s j b' ++
      (if label t (slot .ht2 j (used .ht2 s j)) = b' then [used .ht2 s j] else []) :=
    fun b' => chainIdx_succ U rfl old
  have hc : ∀ b', ∀ i ∈ chainIdx .ht2 s j b', i < capacity .ht2 j :=
    fun b' i h => by have := (mem_chainIdx h).1; omega
  refine ⟨fun i hi => ?_, fun b' hb' => ?_⟩
  · rw [U] at hi
    by_cases e : i < used .ht2 s j
    · rw [old i e]; exact bk.labels i e
    · obtain rfl : i = used .ht2 s j := by omega
      rw [L]; exact hb
  · rw [head_ptr hj' b', cs b']
    have lks := bk.chains b' hb'
    rw [head_ptr hj' b'] at lks
    by_cases e : b' = b
    · subst e
      rw [if_pos L]
      exact linked_snoc hj' _ _ lks (hc b') chainIdx_nodup
        (fun k hk => hd_ne_link hj hb (hc b' k hk)) (fH b' hb)
        (fun i hi h => fN i (mem_chainIdx hi).1 h) E N
    · rw [if_neg (by rw [L]; exact fun h => e h.symm), List.append_nil]
      have hne : hd j b' ≠ endA j (hd j b) (chainIdx .ht2 s j b) := by
        rcases endA_cases j (chainIdx .ht2 s j b) (hd j b) with ⟨ea, _⟩ | ⟨k, hk, ek⟩
        · rw [ea]; exact fun h => e (hd_inj hj hb hb' h)
        · rw [ek]; exact hd_ne_link hj hb' (hc b k hk)
      rw [fH b' hb' hne]
      refine linked_frame _ _ lks (fun i hi => fN i (mem_chainIdx hi).1 ?_)
      rcases endA_cases j (chainIdx .ht2 s j b) (hd j b) with ⟨ea, _⟩ | ⟨k, hk, ek⟩
      · rw [ea]; exact fun h => hd_ne_link hj hb (hc b' i hi) h.symm
      · rw [ek]
        intro h
        have ik := link_inj hj' (hc b' i hi) (hc b k hk) h
        subst ik
        exact e ((mem_chainIdx hi).2.symm.trans (mem_chainIdx hk).2)

#print axioms Buckets.append

/-- The root index after an append of record n = used at the end of the
chain of its label b in root child q: the other child and the root's
cursor dword are unchanged. -/
theorem RootIndex.append {q : Nat} (hq : q = 2 ∨ q = 3) (ri : RootIndex .ht2 s)
    (r2 : used .ht2 s 2 ≤ capacity .ht2 2) (r3 : used .ht2 s 3 ≤ capacity .ht2 3)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) {b : Nat} (hb : b < modulus .ht2 1)
    (h1 : t.getMem (addr 1 + 24) = s.getMem (addr 1 + 24))
    (hO : ∀ a, AreaJ .ht2 (5 - q) a → t.getMem a = s.getMem a)
    (U : used .ht2 t q = used .ht2 s q + 1)
    (L : label t (slot .ht2 q (used .ht2 s q)) = b)
    (N : next t (slot .ht2 q (used .ht2 s q)) = 0)
    (old : ∀ i < used .ht2 s q, label t (slot .ht2 q i) = label s (slot .ht2 q i))
    (fN : ∀ i < used .ht2 s q, slot .ht2 q i + 28 ≠ endA q (hd q b) (chainIdx .ht2 s q b) →
      next t (slot .ht2 q i) = next s (slot .ht2 q i))
    (fH : ∀ b' < modulus .ht2 1, hd q b' ≠ endA q (hd q b) (chainIdx .ht2 s q b) →
      P t (hd q b') = P s (hd q b'))
    (E : P t (endA q (hd q b) (chainIdx .ht2 s q b)) = slot .ht2 q (used .ht2 s q)) :
    RootIndex .ht2 t := by
  have ho : 5 - q = 2 ∨ 5 - q = 3 := by omega
  have ro : used .ht2 s (5 - q) ≤ capacity .ht2 (5 - q) := by
    rcases hq with rfl | rfl
    · exact r3
    · exact r2
  have bkq : Buckets .ht2 s q := by
    rcases hq with rfl | rfl
    · exact ri.left
    · exact ri.right
  have bko : Buckets .ht2 s (5 - q) := by
    rcases hq with rfl | rfl
    · exact ri.right
    · exact ri.left
  have nq := bkq.append hq room hb U L N old fN fH E
  have no := bko.frame ho ro hO
  have sv : RootSaved .ht2 t := by
    intro nz
    rw [cursor_eq h1] at nz
    obtain ⟨lt, pre, i, post, e, cur⟩ := ri.saved nz
    rw [demand_eq h1, cursor_eq h1]
    generalize demand s 1 = σ at lt e cur ⊢
    rcases Nat.mod_two_eq_zero_or_one σ with m | m <;> rw [m] at lt e cur ⊢ <;>
      simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.reduceAdd] at lt e cur ⊢ <;>
      rcases hq with rfl | rfl <;> simp only [Nat.reduceSub] at hO ro U L N old ⊢
    -- σ even, q = 2: q supplies
    · exact ⟨by rw [U]; omega, pre, i, post, by rw [chainIdx_eq hO (by decide) ro, old _ lt]; exact e, cur⟩
    -- σ even, q = 3: q holds the partners
    · refine ⟨by rw [used_eq hO]; exact lt, pre, i, post ++
        (if label t (slot .ht2 3 (used .ht2 s 3)) = label s (slot .ht2 2 (σ / 2)) then [used .ht2 s 3] else []),
        ?_, cur⟩
      rw [chainIdx_succ U rfl old, label_eq hO (by decide) (by omega), e]
      simp
    -- σ odd, q = 2: q holds the partners
    · refine ⟨by rw [used_eq hO]; exact lt, pre, i, post ++
        (if label t (slot .ht2 2 (used .ht2 s 2)) = label s (slot .ht2 3 (σ / 2)) then [used .ht2 s 2] else []),
        ?_, cur⟩
      rw [chainIdx_succ U rfl old, label_eq hO (by decide) (by omega), e]
      simp
    -- σ odd, q = 3: q supplies
    · exact ⟨by rw [U]; omega, pre, i, post, by rw [chainIdx_eq hO (by decide) ro, old _ lt]; exact e, cur⟩
  rcases hq with rfl | rfl
  · exact ⟨nq, no, sv⟩
  · exact ⟨no, nq, sv⟩

#print axioms RootIndex.append

/-! ### The machine: a root child appends into the root index -/

variable {q : Nat}

/-- Where the chain end the helper writes lies: in the list area of q, on
a 4-byte word; the head of the bucket or the +28 link of an older record. -/
theorem endA_loc (hq : q = 2 ∨ q = 3) {b : Nat} (hb : b < modulus .ht2 1)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) :
    (endA q (hd q b) (chainIdx .ht2 s q b)).toNat % 4 = 0 ∧
    listNat .ht2 q ≤ (alignToDword (endA q (hd q b) (chainIdx .ht2 s q b))).toNat ∧
    (alignToDword (endA q (hd q b) (chainIdx .ht2 s q b))).toNat < listNat .ht2 q + 72 * capacity .ht2 q ∧
    (endA q (hd q b) (chainIdx .ht2 s q b) = hd q b ∨
      ∃ k < used .ht2 s q, endA q (hd q b) (chainIdx .ht2 s q b) = slot .ht2 q k + 28) := by
  have hq' : q < 1984 := by omega
  have m := View.listNat_mod .ht2 q
  have h := Geom.listNat_high .ht2 hq'
  obtain ⟨m1, m2⟩ := mod_small .ht2 q hq
  rcases endA_cases q (chainIdx .ht2 s q b) (hd q b) with ⟨e, _⟩ | ⟨k, hk, e⟩
  · rw [e]
    have hn := hd_nat hq hb
    refine ⟨by rw [hn]; omega, ?_, ?_, Or.inl rfl⟩ <;> rw [alignToDword_toNat, hn] <;> omega
  · have kl := (mem_chainIdx hk).1
    rw [e]
    have n := slot_toNat hq' (show k ≤ capacity .ht2 q by omega)
    have v : (slot .ht2 q k + 28).toNat = listNat .ht2 q + 32 * k + 28 := by
      rw [BitVec.toNat_add, n, show (28 : Word).toNat = 28 from rfl]; omega
    refine ⟨by rw [v]; omega, ?_, ?_, Or.inr ⟨k, kl, rfl⟩⟩ <;> rw [alignToDword_toNat, v] <;> omega

/-- A match in root child q: the record is built, the helper walks the
chain of its label in the root index, and either appends it, with the
root index kept, and returns into the root, or stops at Miss. -/
theorem root_child_append (H : MachineState → BitVec 256) {u : MachineState}
    (pc : u.pc = TopSeek.loc 0x4f2c 115) (x4 : u.getReg .x4 = addr q) (rg : View.Regs u)
    (q2 : 2 ≤ q) (q3 : q < 4) (fx : View.Fixed .ht2 q s) (fx1 : View.Fixed .ht2 1 s)
    (fl : View.Filled .ht2 q s) (room : used .ht2 s q + 1 ≤ capacity .ht2 q)
    (keepU : ∀ a, a ≠ addr q + 24 → u.getMem a = s.getMem a)
    {a b : Nat} (ha : a < capacity .ht2 (2*q)) (hb : b < capacity .ht2 (2*q+1))
    (x17 : u.getReg .x17 = slot .ht2 (2*q) a) (x18 : u.getReg .x18 = slot .ht2 (2*q+1) b)
    (ri : RootIndex .ht2 s) (r2 : used .ht2 s 2 ≤ capacity .ht2 2)
    (r3 : used .ht2 s 3 ≤ capacity .ht2 3) :
    ∃ s1 s4, Steps SignerLog.image u (1+12) (1+12) s1 ∧ s1.pc = TopSeek.loc 0x4f2c 128 ∧
      View.Regs s1 ∧ Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
      ∃ t k, Steps SignerLog.image s4 k k t ∧ k ≤ 2568 ∧
        ((∃ t', Steps SignerLog.image t 3 3 t' ∧ t'.pc = LowerFrames.seekPC .ht2 + 72 ∧
            t'.getReg .x4 = addr q ∧ View.Regs t' ∧
            (∀ x, ¬ View.Touched .ht2 q x → x ≠ addr q + 24 → t'.getMem x = s.getMem x) ∧
            t'.getMem (addr q + 24) = u.getMem (addr q + 24) ∧
            used .ht2 t' q = used .ht2 s q + 1 ∧
            t'.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1
              ((lists .ht2 q + w (32*(used .ht2 s q + 1))).truncate 32) ∧
            word t' (slot .ht2 q (used .ht2 s q)) 16 = slot .ht2 (2*q) a ∧
            word t' (slot .ht2 q (used .ht2 s q)) 20 = slot .ht2 (2*q+1) b ∧
            (∀ i, i < used .ht2 s q → word t' (slot .ht2 q i) 16 = word s (slot .ht2 q i) 16 ∧
              word t' (slot .ht2 q i) 20 = word s (slot .ht2 q i) 20) ∧
            RootIndex .ht2 t') ∨
         (t.pc = 0x5414 ∧ t.mem = s4.mem ∧ View.Regs t)) := by
  obtain ⟨s1, s4, r1, p1, RS1, r4, p4, x44, RS4, x8v, keep4, cur4, l16, l20, old4, x16m, w24, w28,
    lf, adq, bk4, rest⟩ := View.root_child_chain H pc x4 rg q2 q3 fx fx1 fl room keepU ha hb x17 x18
  refine ⟨s1, s4, r1, p1, RS1, r4, ?_⟩
  have hq : q = 2 ∨ q = 3 := by omega
  have hq' : q < 1984 := by omega
  have m8 := View.listNat_mod .ht2 q
  have hl := Geom.listNat_high .ht2 hq'
  have low := Geom.listNat_low .ht2 q
  have aq := addr_nat (Nat.le_of_lt hq')
  unfold base at aq
  obtain ⟨mo1, mo2⟩ := mod_small .ht2 q hq
  have bkq : Buckets .ht2 s q := by
    rcases hq with h | h <;> rw [h]
    · exact ri.left
    · exact ri.right
  have so : ∀ i o, i ≤ capacity .ht2 q → o < 64 →
      (slot .ht2 q i + BitVec.ofNat 64 o).toNat = listNat .ht2 q + 32 * i + o := by
    intro i o hi ho
    rw [BitVec.toNat_add, slot_toNat hq' hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega)]
    omega
  -- s4 agrees with s on the list area of q off record n
  have G4 : ∀ y : Word, listNat .ht2 q ≤ (alignToDword y).toNat →
      (alignToDword y).toNat < listNat .ht2 q + 72 * capacity .ht2 q →
      ((alignToDword y).toNat < listNat .ht2 q + 32 * used .ht2 s q ∨
        listNat .ht2 q + 32 * used .ht2 s q + 32 ≤ (alignToDword y).toNat) →
      s4.getWord32 y = s.getWord32 y := fun y h1 h2 h3 => by
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, lf _ h1 h2 h3]
  have lk := bkq.chains _ x16m
  rw [head_ptr hq' _] at lk
  have ns : ∀ i ∈ chainIdx .ht2 s q (s4.getReg .x16).toNat,
      next s4 (slot .ht2 q i) = next s (slot .ht2 q i) := by
    intro i hi
    have il := (mem_chainIdx hi).1
    rw [next_ptr hq' (by omega), next_ptr hq' (by omega)]
    unfold LogHeads.Append.pointer
    have v := so i 28 (by omega) (by decide)
    rw [G4 _ ?_ ?_ (Or.inl ?_)] <;> rw [alignToDword_toNat, show (28 : Word) = BitVec.ofNat 64 28 from rfl, v] <;> omega
  have hn := hd_nat hq x16m
  have hdP : P s4 (hd q (s4.getReg .x16).toNat) = P s (hd q (s4.getReg .x16).toNat) := by
    unfold LogHeads.Append.pointer
    rw [G4 _ ?_ ?_ (Or.inr ?_)] <;> rw [alignToDword_toNat, hn] <;> omega
  have lk4 : Linked .ht2 s4 q (P s4 (hd q (s4.getReg .x16).toNat))
      (chainIdx .ht2 s q (s4.getReg .x16).toNat) := by
    rw [hdP]; exact linked_frame _ _ lk ns
  have hdv : accessValid (hd q (s4.getReg .x16).toNat) 4 = true := by
    apply accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> rw [hn] <;> omega
  have hc : ∀ i ∈ chainIdx .ht2 s q (s4.getReg .x16).toNat, i < capacity .ht2 q :=
    fun i hi => by have := (mem_chainIdx hi).1; omega
  have ch := chain_of_linked hq' _ _ _ hc hdv rfl lk4
  rw [← show LogHeads.Append.bucket s4 = hd q (s4.getReg .x16).toNat from bk4] at ch
  obtain ⟨t, k, rt, hk, acc, miss⟩ := rest _ _ ch
  refine ⟨t, k, rt, hk, ?_⟩
  by_cases ok : LogHeads.Append.Accept s4
    ((chainIdx .ht2 s q (s4.getReg .x16).toNat).map (slot .ht2 q)) 256
  swap
  · exact Or.inr (miss ok)
  left
  obtain ⟨t', rt', pt', x4t, RSt, mt⟩ := acc ok
  refine ⟨t', rt', pt', x4t, RSt, ?_⟩
  have bk4' : LogHeads.Append.bucket s4 = hd q (s4.getReg .x16).toNat := bk4
  rw [bk4'] at mt
  obtain ⟨d4, dlo, dhi, dc⟩ := endA_loc (s := s) hq x16m room
  generalize hD : endA q (hd q (s4.getReg .x16).toNat) (chainIdx .ht2 s q (s4.getReg .x16).toNat) = d
    at mt d4 dlo dhi dc
  have sn := slot_toNat hq' (show used .ht2 s q ≤ capacity .ht2 q by omega)
  have tS : ∀ y, y ≠ addr q →
      t'.getMem y = (s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getMem y :=
    fun y h => by rw [mt y, if_neg h]
  have S4m : ∀ y, y ≠ alignToDword d →
      (s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getMem y = s4.getMem y :=
    fun y h => by rw [WordMem.setWord32_eq, MachineState.getMem_setMem_ne h]
  have hiq : ∀ y : Word, 0xc0000 ≤ y.toNat → y ≠ addr q := fun y h e => by
    rw [e, aq] at h; omega
  have outL : ∀ y : Word,
      ¬ (listNat .ht2 q ≤ y.toNat ∧ y.toNat < listNat .ht2 q + 72 * capacity .ht2 q) →
      y ≠ alignToDword d :=
    fun y h e => h ⟨by rw [e]; exact dlo, by rw [e]; exact dhi⟩
  have keepT : ∀ x, ¬ View.Touched .ht2 q x → x ≠ addr q + 24 → t'.getMem x = s.getMem x := by
    intro x nt h24
    have nq : x ≠ addr q := fun e => nt (Or.inl e)
    have nl : ¬ (listNat .ht2 q ≤ x.toNat ∧ x.toNat < listNat .ht2 q + 72 * capacity .ht2 q) :=
      fun h => nt (Or.inr (Or.inr h))
    rw [tS x nq, S4m x (outL x nl), keep4 x nt h24]
  have q24 : (addr q + 24).toNat = 0x92000 + 64 * q + 24 := by
    rw [BitVec.toNat_add, aq, show (24 : Word).toNat = 24 from rfl]; omega
  have curT : t'.getMem (addr q + 24) = u.getMem (addr q + 24) := by
    rw [tS _ (fun e => by have := congrArg BitVec.toNat e; rw [q24, aq] at this; omega),
      S4m _ (outL _ (by rw [q24]; omega)), cur4]
  have usedT : used .ht2 t' q = used .ht2 s q + 1 := by
    rw [show used .ht2 t' q = ((word t' (addr q) 4).toNat - (lists .ht2 q).toNat) / 32 from rfl]
    unfold word
    rw [show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero, mt (addr q), if_pos rfl,
      show byteOffset (BitVec.ofNat 64 4) / 4 = 1 from rfl,
      (WordMem.extractWord32_replaceWord32_same _ _).2]
    have v : (slot .ht2 q (used .ht2 s q) + 32).toNat = listNat .ht2 q + 32 * used .ht2 s q + 32 := by
      rw [BitVec.toNat_add, sn, show (32 : Word).toNat = 32 from rfl]; omega
    rw [CapEngine.zext_trunc (by rw [v]; omega), v, Geom.lists_nat .ht2 q (by omega)]
    omega
  -- dwords of the list area off the written word
  have dne8 : ∀ y : Word, y.toNat % 8 = 0 → y.toNat < listNat .ht2 q + 32 * capacity .ht2 q →
      (∀ k < used .ht2 s q, y.toNat ≠ listNat .ht2 q + 32 * k + 24) → y ≠ alignToDword d := by
    intro y y8 yl yk e
    have := congrArg BitVec.toNat e
    rcases dc with h | ⟨k, kl, h⟩
    · rw [h, alignToDword_toNat, hn] at this; omega
    · rw [h, alignToDword_toNat, show (28 : Word) = BitVec.ofNat 64 28 from rfl,
        so k 28 (by omega) (by decide)] at this
      exact yk k kl (by omega)
  have mid : ∀ i o, i ≤ used .ht2 s q → o < 32 → o % 8 = 0 →
      (i = used .ht2 s q ∨ o ≠ 24) →
      t'.getMem (slot .ht2 q i + BitVec.ofNat 64 o) = s4.getMem (slot .ht2 q i + BitVec.ofNat 64 o) := by
    intro i o hi ho o8 hio
    have v := so i o (by omega) (by omega)
    rw [tS _ (hiq _ (by rw [v]; omega)), S4m _ (dne8 _ (by rw [v]; omega) (by rw [v]; omega)
      (fun k kl => by rw [v]; omega))]
  have w16 : ∀ i, i ≤ used .ht2 s q → word t' (slot .ht2 q i) 16 = word s4 (slot .ht2 q i) 16 := by
    intro i hi; unfold word
    rw [show alignToDword (BitVec.ofNat 64 16) = BitVec.ofNat 64 16 from rfl,
      mid i 16 hi (by decide) (by decide) (Or.inr (by decide))]
  have w20 : ∀ i, i ≤ used .ht2 s q → word t' (slot .ht2 q i) 20 = word s4 (slot .ht2 q i) 20 := by
    intro i hi; unfold word
    rw [show alignToDword (BitVec.ofNat 64 20) = BitVec.ofNat 64 16 from rfl,
      mid i 16 hi (by decide) (by decide) (Or.inr (by decide))]
  -- four-byte words of the list area
  have tW : ∀ y, alignToDword y ≠ addr q →
      t'.getWord32 y = (s4.setWord32 d ((slot .ht2 q (used .ht2 s q)).truncate 32)).getWord32 y :=
    fun y h => by rw [WordMem.getWord32_eq, WordMem.getWord32_eq, tS _ h]
  have route : ∀ y : Word, y ≠ d → y.toNat % 4 = 0 → listNat .ht2 q ≤ (alignToDword y).toNat →
      (alignToDword y).toNat < listNat .ht2 q + 72 * capacity .ht2 q →
      ((alignToDword y).toNat < listNat .ht2 q + 32 * used .ht2 s q ∨
        listNat .ht2 q + 32 * used .ht2 s q + 32 ≤ (alignToDword y).toNat) →
      t'.getWord32 y = s.getWord32 y := by
    intro y hy y4 h1 h2 h3
    rw [tW y (hiq _ (by omega)), WordMem.getWord32_setWord32_ne _ _ _ _ d4 y4 (fun e => hy e.symm),
      G4 y h1 h2 h3]
  have dne : ∀ y : Word, y.toNat < listNat .ht2 q + 32 * capacity .ht2 q →
      (∀ k < used .ht2 s q, y.toNat ≠ listNat .ht2 q + 32 * k + 28) → y ≠ d := by
    intro y yl yk e
    have := congrArg BitVec.toNat e
    rcases dc with h | ⟨k, kl, h⟩
    · rw [h, hn] at this; omega
    · rw [h, show (28 : Word) = BitVec.ofNat 64 28 from rfl, so k 28 (by omega) (by decide)] at this
      exact yk k kl this
  have al : ∀ i, i ≤ capacity .ht2 q → (slot .ht2 q i).toNat % 8 = 0 := fun i hi => slot_mod hq' hi
  -- the five inputs of the root index update
  have h1 : t'.getMem (addr 1 + 24) = s.getMem (addr 1 + 24) := by
    have a1 := addr_nat (show 1 ≤ 1984 by decide)
    unfold base at a1
    have v : (addr 1 + 24).toNat = 0x92000 + 64 + 24 := by
      rw [BitVec.toNat_add, a1, show (24 : Word).toNat = 24 from rfl]
    apply keepT
    · rintro (e | e | ⟨e, _⟩)
      · have := congrArg BitVec.toNat e; rw [v, aq] at this; omega
      · exact e (Or.inr (by rw [v]; decide))
      · rw [v] at e; omega
    · intro e; have := congrArg BitVec.toNat e; rw [v, q24] at this; omega
  have hO : ∀ y, AreaJ .ht2 (5 - q) y → t'.getMem y = s.getMem y := by
    intro y hy
    have e3 : Geom.listNat .ht2 3 = Geom.listNat .ht2 2 + 72 * capacity .ht2 2 := rfl
    have e4 : Geom.listNat .ht2 4 = Geom.listNat .ht2 3 + 72 * capacity .ht2 3 := rfl
    have l4 := Geom.listNat_high .ht2 (show 3 < 1984 by decide)
    have ao := addr_nat (show 5 - q ≤ 1984 by omega)
    unfold base at ao
    apply keepT
    · rintro (e | e | ⟨e1, e2⟩)
      · rcases hy with hy | ⟨y1, y2⟩
        · rw [hy] at e; have := congrArg BitVec.toNat e; rw [ao, aq] at this; omega
        · rw [e, aq] at y1; have := Geom.listNat_low .ht2 (5 - q); omega
      · rcases hy with hy | ⟨y1, y2⟩
        · exact e (Or.inr (by rw [hy, ao]; omega))
        · exact e (Or.inr (by have := Geom.listNat_low .ht2 (5 - q); omega))
      · rcases hy with hy | ⟨y1, y2⟩
        · rw [hy, ao] at e1; omega
        · rcases hq with rfl | rfl
          · simp only [Nat.reduceSub] at y1 y2; omega
          · simp only [Nat.reduceSub] at y1 y2; omega
    · intro e
      rcases hy with hy | ⟨y1, y2⟩
      · rw [hy] at e; have := congrArg BitVec.toNat e; rw [ao, q24] at this; omega
      · rw [e, q24] at y1; have := Geom.listNat_low .ht2 (5 - q); omega
  have Lt : label t' (slot .ht2 q (used .ht2 s q)) = (s4.getReg .x16).toNat := by
    unfold label word
    rw [show alignToDword (BitVec.ofNat 64 24) = BitVec.ofNat 64 24 from rfl,
      mid _ 24 (Nat.le_refl _) (by decide) (by decide) (Or.inl rfl)]
    have := w24; unfold word at this
    rw [show alignToDword (BitVec.ofNat 64 24) = BitVec.ofNat 64 24 from rfl] at this
    rw [this]
  have Nt : next t' (slot .ht2 q (used .ht2 s q)) = 0 := by
    unfold next word
    rw [show alignToDword (BitVec.ofNat 64 28) = BitVec.ofNat 64 24 from rfl,
      mid _ 24 (Nat.le_refl _) (by decide) (by decide) (Or.inl rfl)]
    have := w28; unfold word at this
    rw [show alignToDword (BitVec.ofNat 64 28) = BitVec.ofNat 64 24 from rfl] at this
    exact this
  have oldT : ∀ i < used .ht2 s q, label t' (slot .ht2 q i) = label s (slot .ht2 q i) := by
    intro i hi
    have v := so i 24 (by omega) (by decide)
    unfold label
    rw [TopSeek.word_eq_getWord32 (al i (by omega)), TopSeek.word_eq_getWord32 (al i (by omega)),
      route _ (dne _ (by rw [v]; omega) (fun k _ => by rw [v]; omega)) (by rw [v]; omega)]
    all_goals rw [alignToDword_toNat, v]; omega
  have fNT : ∀ i < used .ht2 s q, slot .ht2 q i + 28 ≠ d →
      next t' (slot .ht2 q i) = next s (slot .ht2 q i) := by
    intro i hi hne
    have v := so i 28 (by omega) (by decide)
    unfold next
    rw [TopSeek.word_eq_getWord32 (al i (by omega)), TopSeek.word_eq_getWord32 (al i (by omega)),
      route _ (by rwa [show BitVec.ofNat 64 28 = (28 : Word) from rfl]) (by rw [v]; omega)]
    all_goals rw [alignToDword_toNat, v]; omega
  have fHT : ∀ b' < modulus .ht2 1, hd q b' ≠ d → P t' (hd q b') = P s (hd q b') := by
    intro b' hb' hne
    have v := hd_nat hq hb'
    unfold LogHeads.Append.pointer
    rw [route _ hne (by rw [v]; omega)]
    all_goals rw [alignToDword_toNat, v]; omega
  have ET : P t' d = slot .ht2 q (used .ht2 s q) := by
    unfold LogHeads.Append.pointer
    rw [tW d (hiq _ (by omega)), WordMem.getWord32_setWord32_same,
      CapEngine.zext_trunc (by rw [sn]; omega)]
  have hiT : t'.getMem (addr q) = replaceWord32 (s.getMem (addr q)) 1
      ((lists .ht2 q + w (32*(used .ht2 s q + 1))).truncate 32) := by
    rw [mt, if_pos rfl, S4m _ (fun e => by have := congrArg BitVec.toNat e; rw [aq] at this; omega),
      adq, View.slot_next hq' room]
    rfl
  subst hD
  refine ⟨keepT, curT, usedT, hiT, by rw [w16 _ (Nat.le_refl _)]; exact l16,
    by rw [w20 _ (Nat.le_refl _)]; exact l20,
    fun i hi => ⟨by rw [w16 i (by omega)]; exact (old4 i hi).1, by rw [w20 i (by omega)]; exact (old4 i hi).2⟩,
    ?_⟩
  exact ri.append hq r2 r3 room x16m h1 hO usedT Lt Nt oldT fNT fHT ET

#print axioms root_child_append

/-! ### The root scan -/

theorem linked_drop : ∀ (pre : List Nat) (x : Word) {i : Nat} {post : List Nat},
    Linked .ht2 s j x (pre ++ i :: post) → Linked .ht2 s j (next s (slot .ht2 j i)) post
  | [], _, _, _, ⟨_, rest⟩ => rest
  | _ :: pre, _, _, _, ⟨_, rest⟩ => linked_drop pre _ rest

theorem a1_nat : (addr 1).toNat = 0x92000 + 64 := by
  have a := addr_nat (show 1 ≤ 1984 by decide); unfold base at a; exact a

/-- The root cursor as the Scan helper reads it. -/
theorem cursor_ptr : cursor s 1 = P s (addr 1 + 28) := by
  unfold cursor LogHeads.Append.pointer
  rw [TopSeek.word_eq_getWord32 (by rw [a1_nat])]; rfl

/-- The word the root scan starts from: the saved link, or the head of
the partner bucket of the supplier's label on fresh entry. -/
def sel (s : MachineState) : Word :=
  if cursor s 1 = 0 then
    hd (2 + (1 - demand s 1 % 2)) (label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)))
  else cursor s 1

/-- The scan from `sel` walks the rest of the partner chain. -/
theorem selected_chain (ri : RootIndex .ht2 s)
    (rs : demand s 1 / 2 < used .ht2 s (2 + demand s 1 % 2))
    (r2 : used .ht2 s 2 ≤ capacity .ht2 2) (r3 : used .ht2 s 3 ≤ capacity .ht2 3) :
    ∃ pre post, chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
        (label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ post ∧
      (cursor s 1 ≠ 0 → pre ≠ []) ∧
      Linked .ht2 s (2 + (1 - demand s 1 % 2)) (P s (sel s)) post := by
  have m2 := Nat.mod_lt (demand s 1) (show 0 < 2 by decide)
  have hsup : 2 + demand s 1 % 2 = 2 ∨ 2 + demand s 1 % 2 = 3 := by omega
  have hpar : 2 + (1 - demand s 1 % 2) = 2 ∨ 2 + (1 - demand s 1 % 2) = 3 := by omega
  have bk : ∀ j, j = 2 ∨ j = 3 → Buckets .ht2 s j := fun j h => by
    rcases h with rfl | rfl
    · exact ri.left
    · exact ri.right
  have rmk : ∀ j, j = 2 ∨ j = 3 → used .ht2 s j ≤ capacity .ht2 j := fun j h => by
    rcases h with rfl | rfl
    · exact r2
    · exact r3
  have rsup := rmk _ hsup
  have lbl := (bk _ hsup).labels _ rs
  have ch := (bk _ hpar).chains _ lbl
  rw [head_ptr (by omega) _] at ch
  by_cases z : cursor s 1 = 0
  · refine ⟨[], _, rfl, fun h => absurd z h, ?_⟩
    unfold sel; rw [if_pos z]; exact ch
  · obtain ⟨_, pre, i, post, e, cur⟩ := ri.saved z
    refine ⟨pre ++ [i], post, by rw [e]; simp, fun _ => by simp, ?_⟩
    rw [e] at ch
    have il := chainIdx_lt (show i ∈ _ by rw [e]; simp)
    have rpar := rmk _ hpar
    unfold sel; rw [if_neg z, cur, ← next_ptr (by omega) (by omega)]
    exact linked_drop pre _ ch

/-- A write of the root cursor word: the demand stays, the cursor is the
written word, and nothing else changes. -/
theorem root_dword {v : BitVec 32}
    (ht : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28) v).getMem a) :
    demand t 1 = demand s 1 ∧ cursor t 1 = v.zeroExtend 64 ∧
      ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a := by
  have a1 := a1_nat
  have al : alignToDword (addr 1 + 28) = addr 1 + 24 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_add, a1]; rfl
  have tw : ∀ a, t.getWord32 a = (s.setWord32 (addr 1 + 28) v).getWord32 a := fun a => by
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, ht]
  refine ⟨?_, ?_, fun a h => by rw [ht, WordMem.setWord32_eq, al, MachineState.getMem_setMem_ne h]⟩
  · unfold demand
    rw [TopSeek.word_eq_getWord32 (by rw [a1]), TopSeek.word_eq_getWord32 (by rw [a1]), tw,
      WordMem.getWord32_setWord32_ne _ _ _ _ (by rw [BitVec.toNat_add, a1]; rfl)
        (by rw [BitVec.toNat_add, a1]; rfl) (by
          intro e'; have := congrArg BitVec.toNat e'
          rw [BitVec.toNat_add, BitVec.toNat_add, a1] at this; simp at this)]
  · rw [cursor_ptr]; unfold LogHeads.Append.pointer
    rw [tw, WordMem.getWord32_setWord32_same]

/-- The root cursor dword: an offer saves the partner's +28 link there. -/
theorem RootIndex.offer (ri : RootIndex .ht2 s)
    (rs : demand s 1 / 2 < used .ht2 s (2 + demand s 1 % 2))
    (r2 : used .ht2 s 2 ≤ capacity .ht2 2) (r3 : used .ht2 s 3 ≤ capacity .ht2 3)
    {pre post : List Nat} {i : Nat}
    (e : chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
        (label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ i :: post)
    (ht : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
      ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a) :
    RootIndex .ht2 t := by
  have m2 := Nat.mod_lt (demand s 1) (show 0 < 2 by decide)
  have hsup : 2 + demand s 1 % 2 = 2 ∨ 2 + demand s 1 % 2 = 3 := by omega
  have hpar : 2 + (1 - demand s 1 % 2) = 2 ∨ 2 + (1 - demand s 1 % 2) = 3 := by omega
  have a1 := a1_nat
  have al : alignToDword (addr 1 + 28) = addr 1 + 24 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_add, a1]; rfl
  generalize hv : (slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32 = v at ht
  have e1 : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28) v).getMem a := ht
  have gm : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a := fun a h => by
    rw [e1, WordMem.setWord32_eq, al, MachineState.getMem_setMem_ne h]
  have hJ : ∀ j, j = 2 ∨ j = 3 → ∀ a, AreaJ .ht2 j a → t.getMem a = s.getMem a := by
    intro j hj a h
    apply gm
    intro e'
    have := congrArg BitVec.toNat e'
    rw [BitVec.toNat_add, a1, show (24 : Word).toNat = 24 from rfl] at this
    rcases hj with rfl | rfl <;> rcases h with h | ⟨h1, _⟩
    · rw [h] at this; rw [addr_nat (by decide)] at this; unfold base at this; omega
    · have := Geom.listNat_low .ht2 2; omega
    · rw [h] at this; rw [addr_nat (by decide)] at this; unfold base at this; omega
    · have := Geom.listNat_low .ht2 3; omega
  have tw : ∀ a, t.getWord32 a = (s.setWord32 (addr 1 + 28) v).getWord32 a := fun a => by
    rw [WordMem.getWord32_eq, WordMem.getWord32_eq, e1]
  have dm : demand t 1 = demand s 1 := by
    unfold demand
    rw [TopSeek.word_eq_getWord32 (by rw [a1]), TopSeek.word_eq_getWord32 (by rw [a1]), tw,
      WordMem.getWord32_setWord32_ne _ _ _ _ (by rw [BitVec.toNat_add, a1]; rfl)
        (by rw [BitVec.toNat_add, a1]; rfl) (by
          intro e'; have := congrArg BitVec.toNat e'
          rw [BitVec.toNat_add, BitVec.toNat_add, a1] at this; simp at this)]
  have rmk : ∀ j, j = 2 ∨ j = 3 → used .ht2 s j ≤ capacity .ht2 j := fun j h => by
    rcases h with rfl | rfl
    · exact r2
    · exact r3
  have rpar := rmk _ hpar
  have rsup := rmk _ hsup
  have il : i < used .ht2 s (2 + (1 - demand s 1 % 2)) := chainIdx_lt (show i ∈ _ by rw [e]; simp)
  have cr : cursor t 1 = slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28 := by
    rw [cursor_ptr]; unfold LogHeads.Append.pointer
    rw [tw, WordMem.getWord32_setWord32_same, ← hv]
    have n := slot_toNat (show 2 + (1 - demand s 1 % 2) < 1984 by omega)
      (show i ≤ capacity .ht2 _ by omega)
    have hl := Geom.listNat_high .ht2 (show 2 + (1 - demand s 1 % 2) < 1984 by omega)
    exact CapEngine.zext_trunc (by rw [BitVec.toNat_add, n, show (28 : Word).toNat = 28 from rfl]; omega)
  refine ⟨ri.left.frame (Or.inl rfl) r2 (hJ 2 (Or.inl rfl)),
    ri.right.frame (Or.inr rfl) r3 (hJ 3 (Or.inr rfl)), fun _ => ?_⟩
  rw [dm, used_eq (hJ _ hsup), chainIdx_eq (hJ _ hpar) hpar rpar,
    label_eq (hJ _ hsup) hsup (by omega), cr]
  exact ⟨rs, pre, i, post, e, rfl⟩

/-- An advance writes demand + 1 and a zero cursor into the root dword. -/
theorem RootIndex.advance (ri : RootIndex .ht2 s)
    (r2 : used .ht2 s 2 ≤ capacity .ht2 2) (r3 : used .ht2 s 3 ≤ capacity .ht2 3)
    (gm : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a) (z : cursor t 1 = 0) :
    RootIndex .ht2 t := by
  have a1 := a1_nat
  have hJ : ∀ j, j = 2 ∨ j = 3 → ∀ a, AreaJ .ht2 j a → t.getMem a = s.getMem a := by
    intro j hj a h
    apply gm
    intro e'
    have := congrArg BitVec.toNat e'
    rw [BitVec.toNat_add, a1, show (24 : Word).toNat = 24 from rfl] at this
    rcases hj with rfl | rfl <;> rcases h with h | ⟨h1, _⟩
    · rw [h] at this; rw [addr_nat (by decide)] at this; unfold base at this; omega
    · have := Geom.listNat_low .ht2 2; omega
    · rw [h] at this; rw [addr_nat (by decide)] at this; unfold base at this; omega
    · have := Geom.listNat_low .ht2 3; omega
  exact ⟨ri.left.frame (Or.inl rfl) r2 (hJ 2 (Or.inl rfl)),
    ri.right.frame (Or.inr rfl) r3 (hJ 3 (Or.inr rfl)), fun nz => absurd z nz⟩

#print axioms selected_chain
#print axioms RootIndex.offer
#print axioms RootIndex.advance

end Alias29.U2752.LogCap.Root

namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count w base addr_nat aligned count_le)
open LogHeap (lists capacity)
open TopSeek (word)
open Tree (used demand cursor slot range ordinary blocks done)
open Geom (listNat)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : MachineState} {q : Nat}

/-- The scan of a root child q ∈ {2, 3} with room from the partner test
(word 39), with the cursor at sibling record d = done: either the range
runs out and q seeks again, or a partner matches, the pair record is
built and either appended into the root index, returning into the root,
or the helper misses. -/
theorem scan_cut_root (c : CodeAt SignerLog.image 0x4f2c CapEngine.front)
    (H : MachineState → BitVec 256)
    {v : MachineState} {pend : Bool} (inv : Inv .ht2 q pend s)
    (ex : (pend || cursor s q != 0) = true) (path : Path s q) (inner : Inner .ht2 q)
    (q2 : 2 ≤ q) (q3 : q < 4)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) {d : Nat} (hd : done .ht2 s q = d)
    (hdr : d ≤ range (demand s q))
    (pv : v.pc = TopSeek.loc 0x4f2c 39) (hv : v.mem = s.mem) (rgv : Regs v)
    (x4v : v.getReg .x4 = addr q) (x13v : v.getReg .x13 = word s (addr q) 24)
    (x14v : v.getReg .x14 = w (demand s q % 2))
    (x16v : v.getReg .x16 = slot .ht2 (2*q + (1 - demand s q % 2)) d)
    (x20v : v.getReg .x20 = slot .ht2 (2*q + demand s q % 2) (demand s q / 2))
    (x22v : v.getReg .x22 = slot .ht2 (2*q + (1 - demand s q % 2)) (range (demand s q))) :
    ∃ k, k ≤ 4 * (range (demand s q) - d) + 5 ∧
      ((∃ t, Steps SignerLog.image v k k t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s + 4 * d ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 s4 T kk, d + 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image v (k + (1+12)) (k + (1+12)) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
          Steps SignerLog.image s4 kk kk T ∧ kk ≤ 2568 ∧
          ((∃ t', Steps SignerLog.image T 3 3 t' ∧ Ret .ht2 (q/2) t' ∧
              ordinary .ht2 t' + Tree.linear + 2560 + 4 * j = ordinary .ht2 s + 4 * d ∧
              blocks .ht2 t' + 2 = blocks .ht2 s) ∨
           (T.pc = 0x5414 ∧ T.mem = s4.mem ∧ Regs T)))) := by
  have cq : q < 512 := inner.2
  have hq : q < 1984 := by omega
  have frq : Frame .ht2 q := ⟨by omega, show q < 1024 by omega⟩
  have uc := pair_used inv ex inner
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have hB : 2*q + (1 - demand s q % 2) < 1984 := by omega
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have roomb := (inv.filled _ frb).room
  have nbr := Geom.slot_nat .ht2 hB (i := range (demand s q)) (by omega)
  have nbd := Geom.slot_nat .ht2 hB (i := d) (by omega)
  have hib := Geom.listNat_high .ht2 hB
  have lmb := listNat_mod .ht2 (2*q + (1 - demand s q % 2))
  obtain ⟨t, k, rk, hk, out⟩ := LogHeap.Seek.Window.partners (cap_window c)
    (LogHeap.Seek.matchedMid (l := .ht2) (by intro h; cases h) (cap_words c)) pv
    (by rw [x4v]; exact span_addr hq) (range (demand s q) - d)
    (by rw [x16v]; unfold slot; exact ⟨by rw [nbd]; omega, by unfold MEMORY_BYTES; rw [nbd]; omega⟩)
    (by rw [x22v, x16v]; unfold slot; rw [nbr, nbd]; omega)
  refine ⟨k, hk, ?_⟩
  rcases out with ⟨_, pt, wr⟩ | ⟨i, hi, _, _, pt, wr, x17t, x18t⟩
  · obtain ⟨sk, po, pb⟩ := loop_exhaust inv ex path inner (by omega) (by rw [hd]; exact hdr)
      hv x4v x13v rgv pt wr
    rw [hd] at po
    exact Or.inl ⟨t, rk, sk, po, pb⟩
  have sa : TopSeek.stateAddr v = addr q + 24 := by unfold TopSeek.stateAddr; rw [x4v]
  have keepU : ∀ a, a ≠ addr q + 24 → t.getMem a = s.getMem a := fun a h => by
    rw [wr.keep a (by rw [sa]; exact h), mem_get hv]
  have x4t : t.getReg .x4 = addr q := wr.frame.trans x4v
  have rgt : Regs t := regs_keep rgv (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact wr.regs _ (by decide))
  have sv : TopSeek.slot v i = slot .ht2 (2*q + (1 - demand s q % 2)) (d + i) := by
    unfold TopSeek.slot; rw [x16v, slot_add hB (by omega)]
  have st := wr.stored
  rw [sa] at st
  have fr1 : Frame .ht2 1 := ⟨by decide, by decide⟩
  have fin : ∀ a b, a < used .ht2 s (2*q) → b < used .ht2 s (2*q+1) →
      t.getReg .x17 = slot .ht2 (2*q) a → t.getReg .x18 = slot .ht2 (2*q+1) b →
      ∃ j s1 s4 T kk, d + 1 ≤ j ∧ j ≤ range (demand s q) ∧
        Steps SignerLog.image v (k + (1+12)) (k + (1+12)) s1 ∧
        s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
        Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
        Steps SignerLog.image s4 kk kk T ∧ kk ≤ 2568 ∧
        ((∃ t', Steps SignerLog.image T 3 3 t' ∧ Ret .ht2 (q/2) t' ∧
            ordinary .ht2 t' + Tree.linear + 2560 + 4 * j = ordinary .ht2 s + 4 * d ∧
            blocks .ht2 t' + 2 = blocks .ht2 s) ∨
         (T.pc = 0x5414 ∧ T.mem = s4.mem ∧ Regs T)) := by
    intro a b ha hb x17 x18
    have f0 := (inv.filled (2*q) ⟨by omega, show _ < 1024 by omega⟩).room
    have f1 := (inv.filled (2*q+1) ⟨by omega, show _ < 1024 by omega⟩).room
    obtain ⟨s1, s4, r1, p1, g1, r2, T, kk, rT, hkk, res⟩ :=
      Root.root_child_append H pt x4t rgt q2 q3 (inv.fixed q frq) (inv.fixed 1 fr1) (inv.filled q frq) room
        keepU (a := a) (b := b) (by omega) (by omega) x17 x18 inv.root
        (inv.filled 2 (frame_two .ht2).1).room (inv.filled 3 (frame_two .ht2).2).room
    refine ⟨d+i+1, s1, s4, T, kk, by omega, by omega, rk.trans r1, p1, g1, r2, rT, hkk, ?_⟩
    rcases res with ⟨t', rt', pT, x4T, rgT, keepT, curT, -, hiT, lk16, lk20, old, rootT⟩ | miss
    swap
    · exact Or.inr miss
    left
    obtain ⟨w24, w28⟩ := step_word (curT.trans st)
    have ws := step_word (t := s) (p := addr q) (m := s.getMem (addr q + 24)) rfl
    have hdem : demand t' q = demand s q := by
      unfold demand
      rw [w24, (WordMem.extractWord32_replaceWord32_other _ _).2, mem_get hv, ← ws.1]
    have hcur : cursor t' q = slot .ht2 (2*q + (1 - demand s q % 2)) (d+i+1) := by
      unfold cursor
      rw [w28, (WordMem.extractWord32_replaceWord32_same _ _).2, sv, slot_next hB (by omega)]
      have := Geom.slot_nat .ht2 hB (i := d+i+1) (by omega)
      exact CapEngine.zext_trunc (by unfold slot; rw [this]; omega)
    obtain ⟨ret, phi, psi⟩ := ret_of_pair keepT inv ex path inner q2 (Or.inr rootT) room hiT hdem
      (k := d+i+1) (by omega) (by omega) hcur (by omega) ha hb lk16 lk20 old pT x4T rgT
    rw [if_neg (by omega), hd] at phi
    exact ⟨t', rt', ret, phi, psi⟩
  right
  rcases Nat.mod_two_eq_zero_or_one (demand s q) with m | m
  · have u0 : used .ht2 s (2*q) = demand s q / 2 + 1 := by have := uc.1; rw [m] at this; simpa using this
    have u1 : used .ht2 s (2*q+1) = range (demand s q) := by have := uc.2; rw [m] at this; simpa using this
    rw [x14v, m, show (w 0 != 0) = false from rfl] at x17t x18t
    simp only [Bool.false_eq_true, if_false] at x17t x18t
    rw [x20v, m, Nat.add_zero] at x17t
    rw [sv, m] at x18t
    exact fin _ _ (by omega) (by omega) x17t x18t
  · have u1 : used .ht2 s (2*q+1) = demand s q / 2 + 1 := by have := uc.1; rw [m] at this; simpa using this
    have u0 : used .ht2 s (2*q) = range (demand s q) := by have := uc.2; rw [m] at this; simpa using this
    rw [x14v, m, show (w 1 != 0) = true from rfl] at x17t x18t
    simp only [if_true] at x17t x18t
    rw [x20v, m] at x18t
    rw [sv, m, Nat.sub_self, Nat.add_zero] at x17t
    exact fin _ _ (by omega) (by omega) x17t x18t

#print axioms scan_cut_root

/-- The whole return cut of a root child q ∈ {2, 3} with room. -/
theorem ret_cut_root (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (H : MachineState → BitVec 256)
    (rt : Ret .ht2 q s) (q2 : 2 ≤ q) (q3 : q < 4) (room : used .ht2 s q + 1 ≤ capacity .ht2 q) :
    ∃ k, k ≤ 4 * range (demand s q) + 5 ∧
      ((∃ t, Steps SignerLog.image s ((6+9+1+3) + k) ((6+9+1+3) + k) t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 s4 T kk, 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image s ((6+9+1+3) + (k + (1+12))) ((6+9+1+3) + (k + (1+12))) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
          Steps SignerLog.image s4 kk kk T ∧ kk ≤ 2568 ∧
          ((∃ t', Steps SignerLog.image T 3 3 t' ∧ Ret .ht2 (q/2) t' ∧
              ordinary .ht2 t' + Tree.linear + 2560 + 4 * j = ordinary .ht2 s ∧
              blocks .ht2 t' + 2 = blocks .ht2 s) ∨
           (T.pc = 0x5414 ∧ T.mem = s4.mem ∧ Regs T)))) := by
  obtain ⟨v, rv, pv, hv, rgv, x4v, x13v, x14v, x16v, x20v, x22v⟩ := ret_entry c rt q2
  obtain ⟨k, hk, out⟩ := scan_cut_root c H rt.inv rfl rt.path rt.inner q2 q3 room (done_zero rt.fresh)
    (Nat.zero_le _) pv hv rgv x4v x13v x14v x16v x20v x22v
  refine ⟨k, by omega, ?_⟩
  rcases out with ⟨t, r, sk, po, pb⟩ | ⟨j, s1, s4, T, kk, j1, j2, r1, p1, g1, r2, rT, hkk, res⟩
  · exact Or.inl ⟨t, rv.trans r, sk, by simpa using po, pb⟩
  · refine Or.inr ⟨j, s1, s4, T, kk, by omega, j2, rv.trans r1, p1, g1, r2, rT, hkk, ?_⟩
    rcases res with ⟨t', r', ret, phi, psi⟩ | miss
    · exact Or.inl ⟨t', r', ret, by simpa using phi, psi⟩
    · exact Or.inr miss

/-- The cut of a root child q ∈ {2, 3} resuming its saved cursor. -/
theorem saved_cut_root (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (H : MachineState → BitVec 256)
    (sk : Seek .ht2 q s) (inner : Inner .ht2 q) (q2 : 2 ≤ q) (q3 : q < 4)
    (room : used .ht2 s q + 1 ≤ capacity .ht2 q) (live : cursor s q ≠ 0) :
    1 ≤ done .ht2 s q ∧ done .ht2 s q ≤ range (demand s q) ∧
    ∃ k, k ≤ 4 * (range (demand s q) - done .ht2 s q) + 5 ∧
      ((∃ t, Steps SignerLog.image s ((6+9+9+1+3) + k) ((6+9+9+1+3) + k) t ∧ Seek .ht2 q t ∧
          ordinary .ht2 t + 4 * range (demand s q) = ordinary .ht2 s + 4 * done .ht2 s q ∧
          blocks .ht2 t = blocks .ht2 s) ∨
       (∃ j s1 s4 T kk, done .ht2 s q + 1 ≤ j ∧ j ≤ range (demand s q) ∧
          Steps SignerLog.image s ((6+9+9+1+3) + (k + (1+12))) ((6+9+9+1+3) + (k + (1+12))) s1 ∧
          s1.pc = TopSeek.loc 0x4f2c 128 ∧ Regs s1 ∧
          Steps SignerLog.image (writeHash s1 (H s1)) (1+27) (1+45) s4 ∧
          Steps SignerLog.image s4 kk kk T ∧ kk ≤ 2568 ∧
          ((∃ t', Steps SignerLog.image T 3 3 t' ∧ Ret .ht2 (q/2) t' ∧
              ordinary .ht2 t' + Tree.linear + 2560 + 4 * j = ordinary .ht2 s + 4 * done .ht2 s q ∧
              blocks .ht2 t' + 2 = blocks .ht2 s) ∨
           (T.pc = 0x5414 ∧ T.mem = s4.mem ∧ Regs T)))) := by
  have cq : q < 512 := inner.2
  have ex : (false || cursor s q != 0) = true := by
    rw [Bool.false_or]; exact bne_iff_ne.mpr live
  have uc := pair_used sk.inv ex inner
  have m2 : demand s q % 2 < 2 := Nat.mod_lt _ (by decide)
  have frb : Frame .ht2 (2*q + (1 - demand s q % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have roomb := (sk.inv.filled _ frb).room
  obtain ⟨d, d1, dr, ed⟩ := sk.inv.saved q q2 inner live
  have hd := done_slot (l := .ht2) (show 2*q + 1 < 1984 by omega) (k := d) (by omega) ed live
  obtain ⟨v, rv, pv, hv, rgv, x4v, x13v, x14v, x16v, x20v, x22v⟩ :=
    saved_entry c sk inner q2 room live
  rw [ed] at x16v
  obtain ⟨k, hk, out⟩ := scan_cut_root c H sk.inv ex sk.path inner q2 q3 room hd dr pv hv rgv
    x4v x13v x14v x16v x20v x22v
  refine ⟨by omega, by omega, k, by rw [hd]; exact hk, ?_⟩
  rw [hd]
  rcases out with ⟨t, r, skt, po, pb⟩ | ⟨j, s1, s4, T, kk, j1, j2, r1, p1, g1, r2, rT, hkk, res⟩
  · exact Or.inl ⟨t, rv.trans r, skt, po, pb⟩
  · exact Or.inr ⟨j, s1, s4, T, kk, j1, j2, rv.trans r1, p1, g1, r2, rT, hkk, res⟩

#print axioms ret_cut_root
#print axioms saved_cut_root

/-- The root advances its demand with a zero cursor and seeks again:
only its STEP/CUR dword changed. The root's own tests are not in the
potential, so it is unchanged. -/
theorem seek_of_root_advance {t : MachineState} {pend : Bool} (inv : Inv .ht2 1 pend s)
    (ex : (pend || cursor s 1 != 0) = true)
    (keepE : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a)
    (hdem : demand t 1 = demand s 1 + 1) (hcur : cursor t 1 = 0)
    (pc : t.pc = LowerFrames.seekPC .ht2) (x4 : t.getReg .x4 = addr 1) (rg : Regs t) :
    Seek .ht2 1 t ∧ ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s := by
  have keep : ∀ a, ¬ Touched .ht2 1 a → a ≠ addr 1 + 24 → t.getMem a = s.getMem a :=
    fun a _ h => keepE a h
  have cl := count_le .ht2
  have hq : (1 : Nat) < 1984 := by decide
  have dk : ∀ j, j < 1984 → j ≠ 1 → demand t j = demand s j := fun j hj ne => demandP keep hj hq ne
  have ck : ∀ j, j < 1984 → j ≠ 1 → cursor t j = cursor s j := fun j hj ne => cursorP keep hj hq ne
  have uk : ∀ j, j < 1984 → used .ht2 t j = used .ht2 s j := fun j hj => usedE keepE hj hq
  have inner : Inner .ht2 1 := ⟨le_refl _, by decide⟩
  have cq0 : Counts .ht2 1 pend s := by
    have := inv.counts 1 inner; simpa using this
  have rootT : Root.RootIndex .ht2 t := inv.root.advance (inv.filled 2 (frame_two .ht2).1).room
    (inv.filled 3 (frame_two .ht2).2).room keepE hcur
  refine ⟨⟨pc, x4, ⟨rg, ?_, ?_, ?_, ?_, ?_, rootT⟩, .root, ⟨by decide, by decide⟩⟩, ?_, ?_⟩
  · intro j fj; exact fixedE keepE (frame_lt fj) hq (inv.fixed j fj)
  · intro j fj
    have hj := frame_lt fj
    have f := inv.filled j fj
    refine ⟨?_, by rw [uk j hj]; exact f.room⟩
    rw [uk j hj, w32E keepE hj hq (c := 4) (by decide) (Or.inr (by decide))]
    exact f.finish
  · intro j ij
    have hj : j < 1984 := by have := ij.2; omega
    have c := inv.counts j ij
    have j2 : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    by_cases eq : j = 1
    · subst eq
      obtain ⟨e0, e1⟩ := counts_of ex cq0
      simp only [Counts, Bool.and_true, beq_self_eq_true, Bool.false_and, Bool.false_or, hcur,
        bne_self_eq_false]
      rw [uk _ j2, uk _ j3, hdem, e0, e1]
      simp only [ite_false, Nat.add_zero, Bool.false_eq_true]
      rcases Nat.mod_two_eq_zero_or_one (demand s 1) with m | m
      · simp [m]; omega
      · simp [m]; omega
    · simp only [Counts] at c ⊢
      rw [uk _ j2, uk _ j3, dk _ hj eq, ck _ hj eq]
      simpa [eq] using c
  · intro j j2 ij
    have hj : j < 1984 := by have := ij.2; omega
    have sv := inv.saved j j2 ij
    unfold Saved at sv ⊢
    rw [ck _ hj (by omega), dk _ hj (by omega)]
    exact sv
  · intro j j2 ij x r
    have hj : j < 1984 := by have := ij.2; omega
    have j2' : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    obtain ⟨i, ii, xe⟩ := r
    rw [uk j hj] at ii
    have cap := (inv.filled j ⟨ij.1, by have := ij.2; omega⟩).room
    have n := Geom.slot_nat .ht2 hj (show i ≤ capacity .ht2 j by omega)
    have hl := Geom.listNat_high .ht2 hj
    obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, ii, xe⟩
    have k16 : t.getMem (x + 16) = s.getMem (x + 16) := by
      apply keepE
      apply list_ne24 (l := .ht2) (j := j) hq
      rw [xe, BitVec.toNat_add, show (slot .ht2 j i).toNat = _ from n,
        show (16 : Word).toNat = 16 from rfl]
      omega
    have w16 : word t x 16 = word s x 16 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 16) = 16 from rfl, k16]
    have w20 : word t x 20 = word s x 20 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 20) = 16 from rfl, k16]
    rw [w16, w20]
    exact ⟨⟨r16.choose, by rw [uk _ j2']; exact r16.choose_spec.1, r16.choose_spec.2⟩,
      ⟨r20.choose, by rw [uk _ j3]; exact r20.choose_spec.1, r20.choose_spec.2⟩⟩
  · have sl : Tree.slots t = Tree.slots s := by
      unfold Tree.slots Signer.Scan.Stores.UpperOffer.count
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, keepE]
      intro e
      have := congrArg BitVec.toNat e
      rw [show alignToDword (0xb2010 : Word) = 0xb2010 from rfl,
        show (0xb2010 : Word).toNat = 0xb2010 from rfl, BitVec.toNat_add, Root.a1_nat,
        show (24 : Word).toNat = 24 from rfl] at this
      omega
    rw [ordinary_eq, ordinary_eq, sl]
    unfold Tree.frames
    rw [List.map_congr_left (fun j hj => termP keep (by rw [List.mem_range'] at hj; omega) hq
      (by rw [List.mem_range'] at hj; omega))]
  · rw [blocks_eq, blocks_eq]
    unfold Tree.frames
    rw [List.map_congr_left (fun j hj => by
      show 2 * Tree.free .ht2 t j = 2 * Tree.free .ht2 s j
      unfold Tree.free; rw [uk j (by rw [List.mem_range'] at hj; omega)])]

#print axioms seek_of_root_advance

/-! ### The return into the root -/

theorem setWord32_mem_congr {u v : MachineState} (h : u.mem = v.mem) (a : Word) (x : BitVec 32) :
    (u.setWord32 a x).mem = (v.setWord32 a x).mem := by
  unfold MachineState.setWord32 MachineState.setMem MachineState.getMem
  rw [h]

/-- At the root offer stop the frame invariant holds with no pending
record: only the root cursor changed, to a nonzero link, and the root
index is kept. The potential is unchanged. -/
theorem root_offer_inv {t : MachineState} {pend : Bool} (inv : Inv .ht2 1 pend s)
    (ex : (pend || cursor s 1 != 0) = true)
    (keepE : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a)
    (hdem : demand t 1 = demand s 1) (hcur : cursor t 1 ≠ 0)
    (rootT : Root.RootIndex .ht2 t) (rg : Regs t) :
    Inv .ht2 1 false t ∧ ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s := by
  have keep : ∀ a, ¬ Touched .ht2 1 a → a ≠ addr 1 + 24 → t.getMem a = s.getMem a :=
    fun a _ h => keepE a h
  have cl := count_le .ht2
  have hq : (1 : Nat) < 1984 := by decide
  have dk : ∀ j, j < 1984 → j ≠ 1 → demand t j = demand s j := fun j hj ne => demandP keep hj hq ne
  have ck : ∀ j, j < 1984 → j ≠ 1 → cursor t j = cursor s j := fun j hj ne => cursorP keep hj hq ne
  have uk : ∀ j, j < 1984 → used .ht2 t j = used .ht2 s j := fun j hj => usedE keepE hj hq
  have inner : Inner .ht2 1 := ⟨le_refl _, by decide⟩
  have cq0 : Counts .ht2 1 pend s := by
    have := inv.counts 1 inner; simpa using this
  have ext : (false || cursor t 1 != 0) = true := by
    rw [Bool.false_or]; exact bne_iff_ne.mpr hcur
  refine ⟨⟨rg, ?_, ?_, ?_, ?_, ?_, rootT⟩, ?_, ?_⟩
  · intro j fj; exact fixedE keepE (frame_lt fj) hq (inv.fixed j fj)
  · intro j fj
    have hj := frame_lt fj
    have f := inv.filled j fj
    refine ⟨?_, by rw [uk j hj]; exact f.room⟩
    rw [uk j hj, w32E keepE hj hq (c := 4) (by decide) (Or.inr (by decide))]
    exact f.finish
  · intro j ij
    have hj : j < 1984 := by have := ij.2; omega
    have c := inv.counts j ij
    have j2 : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    by_cases eq : j = 1
    · subst eq
      unfold Counts at cq0 ⊢
      simp only at cq0 ⊢
      rw [ex] at cq0
      rw [uk _ j2, uk _ j3, hdem]
      have hc0 : ¬ cursor t 1 = 0#64 := hcur
      simpa [hc0] using cq0
    · simp only [Counts] at c ⊢
      rw [uk _ j2, uk _ j3, dk _ hj eq, ck _ hj eq]
      simpa [eq] using c
  · intro j j2 ij
    have hj : j < 1984 := by have := ij.2; omega
    have sv := inv.saved j j2 ij
    unfold Saved at sv ⊢
    rw [ck _ hj (by omega), dk _ hj (by omega)]
    exact sv
  · intro j j2 ij x r
    have hj : j < 1984 := by have := ij.2; omega
    have j2' : 2*j < 1984 := by have := ij.2; omega
    have j3 : 2*j+1 < 1984 := by have := ij.2; omega
    obtain ⟨i, ii, xe⟩ := r
    rw [uk j hj] at ii
    have cap := (inv.filled j ⟨ij.1, by have := ij.2; omega⟩).room
    have n := Geom.slot_nat .ht2 hj (show i ≤ capacity .ht2 j by omega)
    have hl := Geom.listNat_high .ht2 hj
    obtain ⟨r16, r20⟩ := inv.links j j2 ij x ⟨i, ii, xe⟩
    have k16 : t.getMem (x + 16) = s.getMem (x + 16) := by
      apply keepE
      apply list_ne24 (l := .ht2) (j := j) hq
      rw [xe, BitVec.toNat_add, show (slot .ht2 j i).toNat = _ from n,
        show (16 : Word).toNat = 16 from rfl]
      omega
    have w16 : word t x 16 = word s x 16 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 16) = 16 from rfl, k16]
    have w20 : word t x 20 = word s x 20 := by
      unfold word
      rw [show alignToDword (BitVec.ofNat 64 20) = 16 from rfl, k16]
    rw [w16, w20]
    exact ⟨⟨r16.choose, by rw [uk _ j2']; exact r16.choose_spec.1, r16.choose_spec.2⟩,
      ⟨r20.choose, by rw [uk _ j3]; exact r20.choose_spec.1, r20.choose_spec.2⟩⟩
  · have sl : Tree.slots t = Tree.slots s := by
      unfold Tree.slots Signer.Scan.Stores.UpperOffer.count
      rw [WordMem.getWord32_eq, WordMem.getWord32_eq, keepE]
      intro e
      have := congrArg BitVec.toNat e
      rw [show alignToDword (0xb2010 : Word) = 0xb2010 from rfl,
        show (0xb2010 : Word).toNat = 0xb2010 from rfl, BitVec.toNat_add, Root.a1_nat,
        show (24 : Word).toNat = 24 from rfl] at this
      omega
    rw [ordinary_eq, ordinary_eq, sl]
    unfold Tree.frames
    rw [List.map_congr_left (fun j hj => termP keep (by rw [List.mem_range'] at hj; omega) hq
      (by rw [List.mem_range'] at hj; omega))]
  · rw [blocks_eq, blocks_eq]
    unfold Tree.frames
    rw [List.map_congr_left (fun j hj => by
      show 2 * Tree.free .ht2 t j = 2 * Tree.free .ht2 s j
      unfold Tree.free; rw [uk j (by rw [List.mem_range'] at hj; omega)])]

#print axioms root_offer_inv

/-- The root offer stop: the cursor write of an offered partner keeps the
frame invariant (no pending record) and the potential. -/
theorem offer_stop {t : MachineState} {pend : Bool} (inv : Inv .ht2 1 pend s)
    (ex : (pend || cursor s 1 != 0) = true)
    (rs : demand s 1 / 2 < used .ht2 s (2 + demand s 1 % 2))
    {pre post : List Nat} {i : Nat}
    (e : Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
        (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ i :: post)
    (ht : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
      ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a) (rg : Regs t) :
    Inv .ht2 1 false t ∧ ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s := by
  have m2 := Nat.mod_lt (demand s 1) (show 0 < 2 by decide)
  have r2 := (inv.filled 2 (frame_two .ht2).1).room
  have r3 := (inv.filled 3 (frame_two .ht2).2).room
  have rootT := Root.RootIndex.offer inv.root rs r2 r3 e ht
  obtain ⟨dm, cr, gm⟩ := Root.root_dword ht
  have hb : 2 + (1 - demand s 1 % 2) < 1984 := by omega
  have il : i < used .ht2 s (2 + (1 - demand s 1 % 2)) :=
    Root.chainIdx_lt (show i ∈ _ by rw [e]; simp)
  have rpar : used .ht2 s (2 + (1 - demand s 1 % 2)) ≤ capacity .ht2 (2 + (1 - demand s 1 % 2)) :=
    (inv.filled _ ⟨by omega, show _ < 1024 by omega⟩).room
  have sn := Root.slot_toNat hb (show i ≤ capacity .ht2 _ by omega)
  have hl := Geom.listNat_high .ht2 hb
  have lo := Geom.listNat_low .ht2 (2 + (1 - demand s 1 % 2))
  have hcur : cursor t 1 ≠ 0 := by
    rw [cr, CapEngine.zext_trunc (by rw [BitVec.toNat_add, sn, show (28 : Word).toNat = 28 from rfl]; omega)]
    intro z; have := congrArg BitVec.toNat z
    rw [BitVec.toNat_add, sn, show (28 : Word).toNat = 28 from rfl,
      show (0 : Word).toNat = 0 from rfl] at this
    omega
  exact root_offer_inv inv ex gm dm hcur rootT rg

#print axioms offer_stop

/-- A return into the root runs resume, range and the indexed bucket scan:
with an empty partner chain it reaches the advance (word 51), writing
nothing; otherwise it saves the first partner's +28 link in the root
cursor and reaches the pair test (word 44). -/
theorem root_ret_scan (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (rt : Ret .ht2 1 s) :
    ∃ v k, Steps SignerLog.image s ((6+9) + k) ((6+9) + k) v ∧ k ≤ 14 ∧ Regs v ∧
      v.getReg .x4 = addr 1 ∧ v.getReg .x13 = word s (addr 1) 24 ∧
      v.getReg .x14 = w (demand s 1 % 2) ∧
      v.getReg .x20 = slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2) ∧
      ((Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
            (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = [] ∧
          v.pc = TopSeek.loc 0x4f2c 51 ∧ v.mem = s.mem) ∨
       (∃ i post, Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
            (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = i :: post ∧
          v.pc = TopSeek.loc 0x4f2c 44 ∧
          v.getReg .x16 = slot .ht2 (2 + (1 - demand s 1 % 2)) i + 32 ∧
          v.mem = (s.setWord32 (addr 1 + 28)
            ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).mem)) := by
  have m2 : demand s 1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : 2 + demand s 1 % 2 < 1984 := by omega
  have hb : 2 + (1 - demand s 1 % 2) < 1984 := by omega
  have hsup : 2 + demand s 1 % 2 = 2 ∨ 2 + demand s 1 % 2 = 3 := by omega
  have hpar : 2 + (1 - demand s 1 % 2) = 2 ∨ 2 + (1 - demand s 1 % 2) = 3 := by omega
  have frc : Frame .ht2 (2 + demand s 1 % 2) := ⟨by omega, show _ < 1024 by omega⟩
  have frb : Frame .ht2 (2 + (1 - demand s 1 % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have fxc := rt.inv.fixed _ frc
  have fxb := rt.inv.fixed _ frb
  have child : s.getReg .x4 = addr (2 + demand s 1 % 2) := rt.child
  have par : word s (addr (2 + demand s 1 % 2)) 20 = addr 1 := by
    rw [parent_word hc fxc]; congr 1; omega
  have sib : addr (2 + demand s 1 % 2) ^^^ 64 = addr (2 + (1 - demand s 1 % 2)) :=
    sib_xor ⟨1, by decide⟩ ⟨demand s 1 % 2, m2⟩
  have fs20 : TopSeek.field s 20 = addr 1 := by unfold TopSeek.field; rw [child, par]
  obtain ⟨u, ru, pu, ku, x4u, x9u, x8u, x13u, x14u, x16u⟩ :=
    LogHeap.Seek.Window.resume (cap_window c) (s := s) (by rw [rt.pc]; rfl)
      (by rw [child]; exact span_addr hc) (by rw [fs20]; exact span_addr (by decide))
      (by rw [child, sib]; exact span_addr hb)
  rw [fs20] at x4u x13u x14u
  rw [child] at x9u x8u x16u
  rw [sib] at x8u x16u
  have hmu := ku.mem
  have ru' : ∀ r, r ∉ TopSeek.scratch → u.getReg r = s.getReg r := fun r h => ku.regs r h
  have bu : TopSeek.batch u = false := by
    unfold TopSeek.batch; rw [ru' _ (by decide), rt.inv.regs.mode]; rfl
  obtain ⟨t, rtt, ptt, rg⟩ := LogHeap.Seek.Window.range (cap_window c) pu
    (by rw [x8u]; exact span_addr hb) (by rw [x9u]; exact span_addr hc)
  rw [show TopSeek.rowCost u = 9 by simp [TopSeek.rowCost, bu]] at rtt
  rw [show TopSeek.rowPC u = 38 by simp [TopSeek.rowPC, bu]] at ptt
  have hmt : t.mem = s.mem := rg.mem.trans hmu
  have rt' : ∀ r, r ∉ TopSeek.scratch → t.getReg r = s.getReg r := fun r h =>
    (rg.regs r h).trans (ru' r h)
  have dl := word_lt s (addr 1) 24
  have dq : (word s (addr 1) 24).toNat = demand s 1 := rfl
  have x20t : t.getReg .x20 = slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2) := by
    rw [rg.drawPtr]
    unfold TopSeek.current TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x9u, x13u, word_mem hmu, start_word hc fxc, disp_val dl, dq]
    rfl
  have pc38 : t.pc = LogHeads.scanPC .ht2 := by rw [ptt]; rfl
  have uc : used .ht2 s (2 + demand s 1 % 2) = demand s 1 / 2 + 1 := (ret_used rt).1
  have roomc := (rt.inv.filled _ frc).room
  have roomb := (rt.inv.filled _ frb).room
  have r2 := (rt.inv.filled 2 (frame_two .ht2).1).room
  have r3 := (rt.inv.filled 3 (frame_two .ht2).2).room
  have nc := Geom.slot_nat .ht2 hc (i := demand s 1 / 2) (by omega)
  have hlc := Geom.listNat_high .ht2 hc
  have hlb := Geom.listNat_high .ht2 hb
  have lmc := listNat_mod .ht2 (2 + demand s 1 % 2)
  have valid : accessValid (t.getReg .x20 + 24) 4 = true := by
    rw [x20t]
    refine TopSeek.Span.load (size := 32) ⟨?_, ?_⟩ 24 (by decide) (by decide)
    · unfold slot; rw [nc]; omega
    · unfold slot MEMORY_BYTES; rw [nc]; omega
  have root : t.getReg .x4 = t.getReg .x6 := by
    rw [rg.frame, x4u, rt' _ (by decide), rt.inv.regs.root]
  have x8t : t.getReg .x8 = addr (2 + (1 - demand s 1 % 2)) := by rw [rg.other, x8u]
  have cursorV : accessValid (LogHeads.Scan.cur t) 4 = true := by
    unfold LogHeads.Scan.cur; rw [rg.frame, x4u]
    exact (span_addr (show 1 < 1984 by decide)).load 28 (by decide) (by decide)
  have limitV : LogHeads.Scan.saved t = 0 → accessValid (t.getReg .x8 + 8) 4 = true := fun _ => by
    rw [x8t]; exact (span_addr hb).load 8 (by decide) (by decide)
  -- the bucket the scan starts from
  have bk : ∀ j, j = 2 ∨ j = 3 → Root.Buckets .ht2 s j := fun j h => by
    rcases h with rfl | rfl
    · exact rt.inv.root.left
    · exact rt.inv.root.right
  have rs : demand s 1 / 2 < used .ht2 s (2 + demand s 1 % 2) := by omega
  have lbl := (bk _ hsup).labels _ rs
  have ch := (bk _ hpar).chains _ lbl
  rw [Root.head_ptr hb _] at ch
  generalize hB : Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) = B at lbl ch ⊢
  have hn := Root.hd_nat hpar lbl
  have ms := Root.mod_small .ht2 _ hpar
  have sav : LogHeads.Scan.saved t = 0 := by
    unfold LogHeads.Scan.saved LogHeads.Scan.cur
    rw [rg.frame, x4u]
    have := rt.fresh
    rw [Root.cursor_ptr] at this
    unfold LogHeads.Append.pointer at this ⊢
    rw [WordMem.getWord32_eq, mem_get hmt, ← WordMem.getWord32_eq]
    exact this
  have lw : LogHeads.Scan.label t = word s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) 24 := by
    unfold LogHeads.Scan.label LogHeads.Append.pointer
    rw [x20t, TopSeek.word_eq_getWord32 (Root.slot_mod hc (by omega)), WordMem.getWord32_eq,
      mem_get hmt, ← WordMem.getWord32_eq]
    rfl
  have lim : LogHeads.Append.pointer t (t.getReg .x8 + 8) = LogHeap.limit .ht2 (2 + (1 - demand s 1 % 2)) (lists .ht2 (2 + (1 - demand s 1 % 2))) := by
    unfold LogHeads.Append.pointer
    rw [x8t, WordMem.getWord32_eq, mem_get hmt, ← WordMem.getWord32_eq, fxb.limit]
    have := Geom.limit_nat .ht2 hb
    exact CapEngine.zext_trunc (by rw [this]; omega)
  have selE : LogHeads.Scan.selected t = Root.hd (2 + (1 - demand s 1 % 2)) B := by
    unfold LogHeads.Scan.selected LogHeads.Scan.firstSlot
    rw [if_pos sav, lim, lw]
    unfold Root.hd
    congr 1
    have bw := word_lt s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) 24
    have : (word s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) 24).toNat = B := by
      rw [← hB]; rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, this, BitVec.toNat_ofNat]
    omega
  have lmb := listNat_mod .ht2 (2 + (1 - demand s 1 % 2))
  have hdv : accessValid (Root.hd (2 + (1 - demand s 1 % 2)) B) 4 = true := by
    apply ShrincsGolfCandidate.S2795.Machine.Base.accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;> rw [hn] <;> omega
  have hcap : ∀ i ∈ Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2)) B,
      i < capacity .ht2 (2 + (1 - demand s 1 % 2)) :=
    fun i hi => by have := (Root.mem_chainIdx hi).1; omega
  have chn := Root.chain_of_linked hb _ _ _ hcap hdv rfl ch
  rw [← selE] at chn
  obtain ⟨v, k, run, hk, out⟩ := LogHeads.scan_root pc38 valid root cursorV limitV (chn.keep hmt)
  have keepV : ∀ r, r ∉ [Reg.x1, .x16, .x21, .x23] → v.getReg r = t.getReg r := fun r h => by
    have h' : r ∉ LogHeads.Scan.scratch := fun hm => h (by
      unfold LogHeads.Scan.scratch at hm
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl <;> simp)
    rw [out.regs r h']
    cases r <;> first | rfl | exact absurd (by simp) h
  have rgv : Regs v := regs_keep rt.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (keepV _ (by decide)).trans (rt' _ (by decide)))
  have pt : LogHeads.Scan.partner (LogHeads.scanning .ht2 t) =
      LogHeads.Append.pointer s (Root.hd (2 + (1 - demand s 1 % 2)) B) := by
    unfold LogHeads.Scan.partner
    rw [show LogHeads.Scan.selected (LogHeads.scanning .ht2 t) = LogHeads.Scan.selected t from rfl, selE]
    unfold LogHeads.Append.pointer
    rw [show (LogHeads.scanning .ht2 t).getWord32 (Root.hd (2 + (1 - demand s 1 % 2)) B) =
      t.getWord32 (Root.hd (2 + (1 - demand s 1 % 2)) B) from rfl,
      WordMem.getWord32_eq, mem_get hmt, ← WordMem.getWord32_eq]
  refine ⟨v, k, (ru.trans rtt).trans run, by omega, rgv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keepV _ (by decide), rg.frame, x4u]
  · rw [keepV _ (by decide), rg.step, x13u]
  · rw [keepV _ (by decide), rg.side, x14u, TopSeek.side, side_val]; rfl
  · rw [keepV _ (by decide), x20t]
  · cases e : Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2)) B with
    | nil =>
      rw [e] at ch
      have adv := out.advance (by rw [pt]; exact ch)
      refine Or.inl ⟨rfl, ?_, adv.2.trans hmt⟩
      rw [adv.1, show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
      decide
    | cons i post =>
      rw [e] at ch hcap
      have il := hcap i (by simp)
      have sn := Root.slot_toNat hb (Nat.le_of_lt il)
      have nz : LogHeads.Scan.partner (LogHeads.scanning .ht2 t) ≠ 0 := by
        rw [pt, ch.1]; intro z; have := congrArg BitVec.toNat z
        rw [sn, show (0 : Word).toNat = 0 from rfl] at this; have := Geom.listNat_low .ht2 (2 + (1 - demand s 1 % 2)); omega
      have pr := out.pair nz
      rw [pt, ch.1] at pr
      refine Or.inr ⟨i, post, rfl, ?_, pr.2.1, ?_⟩
      · rw [pr.1, show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
        decide
      · rw [pr.2.2]
        have cu : LogHeads.Scan.cur (LogHeads.scanning .ht2 t) = addr 1 + 28 := by
          unfold LogHeads.Scan.cur
          rw [show (LogHeads.scanning .ht2 t).getReg .x4 = t.getReg .x4 from rfl, rg.frame, x4u]
        rw [cu]
        exact setWord32_mem_congr hmt _ _

#print axioms root_ret_scan

/-- The return into the root, cut: either the root advances and seeks
again (empty partner chain), or it reaches the root offer (word 259)
with the pair x17/x18, the first partner's link saved and the root index
intact. -/
theorem root_ret_cut (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (rt : Ret .ht2 1 s) :
    ∃ k, k ≤ 14 ∧
      ((∃ t, Steps SignerLog.image s ((6+9) + k + 4) ((6+9) + k + 4) t ∧ Seek .ht2 1 t ∧
          ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s) ∨
       (∃ t i post, Steps SignerLog.image s ((6+9) + k + (1+3) + 1) ((6+9) + k + (1+3) + 1) t ∧
          t.pc = TopSeek.loc 0x4f2c 259 ∧ Regs t ∧ t.getReg .x4 = addr 1 ∧
          Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
            (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = i :: post ∧
          t.getReg .x17 = (if demand s 1 % 2 = 1 then slot .ht2 (2 + (1 - demand s 1 % 2)) i
            else slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) ∧
          t.getReg .x18 = (if demand s 1 % 2 = 1 then slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)
            else slot .ht2 (2 + (1 - demand s 1 % 2)) i) ∧
          (∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
            ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a) ∧
          Inv .ht2 1 false t ∧ ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s)) := by
  obtain ⟨v, k, run, hk, rgv, x4v, x13v, x14v, x20v, out⟩ := root_ret_scan c rt
  refine ⟨k, hk, ?_⟩
  have inner : Inner .ht2 1 := ⟨le_refl _, by decide⟩
  rcases out with ⟨_, pv, hv⟩ | ⟨i, post, e, pv, x16v, hv⟩
  · obtain ⟨t, rt4, pt, wr, -⟩ := LogHeap.Seek.Window.advance (cap_window c) pv
      (by rw [x4v]; exact span_addr (by decide))
    refine Or.inl ⟨t, run.trans rt4, ?_⟩
    have sa : TopSeek.stateAddr v = addr 1 + 24 := by unfold TopSeek.stateAddr; rw [x4v]
    have keepE : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a := fun a h => by
      rw [wr.keep a (by rw [sa]; exact h), mem_get hv]
    have st := wr.stored
    rw [sa] at st
    obtain ⟨w24, w28⟩ := step_word st
    unfold TopSeek.incWord at w24 w28
    rw [(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1, x13v] at w24
    rw [(WordMem.extractWord32_replaceWord32_same _ _).2] at w28
    have cnt := rt.inv.counts 1 inner
    have f0 := (rt.inv.filled 2 (frame_two .ht2).1).room
    have f1 := (rt.inv.filled 3 (frame_two .ht2).2).room
    have dr := demand_room (show 1 < 992 by decide) (p := true) rfl (by simpa using cnt) f0 f1
    have hi := Geom.listNat_high .ht2 (show 2*1 < 1984 by decide)
    have dq : (word s (addr 1) 24).toNat = demand s 1 := rfl
    have hdem : demand t 1 = demand s 1 + 1 := by
      unfold demand
      rw [w24, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, dq,
        show (1 : Word).toNat = 1 from rfl]
      omega
    have hcur : cursor t 1 = 0 := by unfold cursor; rw [w28]; rfl
    have rgt : Regs t := regs_keep rgv (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact wr.regs _ (by decide))
    exact seek_of_root_advance rt.inv rfl keepE hdem hcur (by rw [pt]; rfl)
      (by rw [wr.frame, x4v]) rgt
  · obtain ⟨u, ro, pu, ku, x4u, x17u, x18u⟩ := root_order c pv
    obtain ⟨t, rp, pt, sm⟩ := CapEngine.root_pair c pu
    have m2 : demand s 1 % 2 < 2 := Nat.mod_lt _ (by decide)
    have rsame : ∀ r, t.getReg r = u.getReg r := sm.1
    have x4t : t.getReg .x4 = addr 1 := by rw [rsame, x4u, x4v]
    have x6t : t.getReg .x6 = addr 1 := by rw [rsame, ku.regs _ (by decide)]; exact rgv.root
    have x4u' : u.getReg .x4 = addr 1 := by rw [x4u, x4v]
    have x6u : u.getReg .x6 = addr 1 := by rw [ku.regs _ (by decide)]; exact rgv.root
    rw [x4u', x6u, beq_self_eq_true, if_pos rfl] at pt
    have ht : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
        ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a := fun a => by
      rw [sm.2, mem_get ku.mem]; unfold MachineState.getMem; rw [hv]
    have uc := (ret_used rt).1
    have r2 := (rt.inv.filled 2 (frame_two .ht2).1).room
    have r3 := (rt.inv.filled 3 (frame_two .ht2).2).room
    have rs : demand s 1 / 2 < used .ht2 s (2 + demand s 1 % 2) := by
      have : used .ht2 s (2 + demand s 1 % 2) = demand s 1 / 2 + 1 := uc
      omega
    have side : (v.getReg .x14 != 0) = decide (demand s 1 % 2 = 1) := by
      rw [x14v]
      rcases Nat.mod_two_eq_zero_or_one (demand s 1) with m | m <;> rw [m] <;> decide
    refine Or.inr ⟨t, i, post, (run.trans ro).trans rp, pt, ?_, by rw [rsame, x4u'], e, ?_, ?_, ht, ?_⟩
    · exact regs_keep rgv (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (rsame _).trans (ku.regs _ (by decide)))
    · rw [rsame, x17u, side, x16v, x20v, BitVec.add_sub_cancel]
      by_cases h : demand s 1 % 2 = 1 <;> simp [h]
    · rw [rsame, x18u, side, x16v, x20v, BitVec.add_sub_cancel]
      by_cases h : demand s 1 % 2 = 1 <;> simp [h]
    · exact offer_stop (pre := []) rt.inv rfl rs e ht (by
        exact regs_keep rgv (fun x hx => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            exact (rsame _).trans (ku.regs _ (by decide))))

#print axioms root_ret_cut

/-! ### The root's saved cursor -/

/-- A seek at the root with a saved cursor resumes the bucket scan from
the saved link: with no later partner it reaches the advance (word 51),
writing nothing; otherwise it saves the next partner's +28 link and
reaches the pair test (word 44). -/
theorem root_saved_scan (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (sk : Seek .ht2 1 s)
    (live : cursor s 1 ≠ 0) :
    ∃ v k, Steps SignerLog.image s ((1+9+9) + k) ((1+9+9) + k) v ∧ k ≤ 14 ∧ Regs v ∧
      v.getReg .x4 = addr 1 ∧ v.getReg .x13 = word s (addr 1) 24 ∧
      v.getReg .x14 = w (demand s 1 % 2) ∧
      v.getReg .x20 = slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2) ∧
      ∃ pre post, Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
            (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ post ∧
        ((post = [] ∧ v.pc = TopSeek.loc 0x4f2c 51 ∧ v.mem = s.mem) ∨
         (∃ i post', post = i :: post' ∧ v.pc = TopSeek.loc 0x4f2c 44 ∧
            v.getReg .x16 = slot .ht2 (2 + (1 - demand s 1 % 2)) i + 32 ∧
            v.mem = (s.setWord32 (addr 1 + 28)
              ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).mem)) := by
  have m2 : demand s 1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hq : (1 : Nat) < 1984 := by decide
  have aq := addr_nat (Nat.le_of_lt hq)
  unfold base at aq
  have hc : 2 + demand s 1 % 2 < 1984 := by omega
  have hb : 2 + (1 - demand s 1 % 2) < 1984 := by omega
  have hsup : 2 + demand s 1 % 2 = 2 ∨ 2 + demand s 1 % 2 = 3 := by omega
  have hpar : 2 + (1 - demand s 1 % 2) = 2 ∨ 2 + (1 - demand s 1 % 2) = 3 := by omega
  have frq : Frame .ht2 1 := ⟨by decide, by decide⟩
  have frc : Frame .ht2 (2 + demand s 1 % 2) := ⟨by omega, show _ < 1024 by omega⟩
  have frb : Frame .ht2 (2 + (1 - demand s 1 % 2)) := ⟨by omega, show _ < 1024 by omega⟩
  have fx := sk.inv.fixed 1 frq
  have fxc := sk.inv.fixed _ frc
  have fxb := sk.inv.fixed _ frb
  have isRoot : TopSeek.root s = true := by
    unfold TopSeek.root; rw [sk.frame, sk.inv.regs.root]; exact beq_self_eq_true _
  obtain ⟨u, ru, pu, x4u, ku⟩ := LogHeap.Seek.seek (.inr ⟨by decide, cap_window c, cap_room c⟩)
    (by rw [sk.pc]; rfl) (by rw [sk.frame]; exact span_addr hq)
  rw [show TopSeek.seekCost s = 1 by simp [TopSeek.seekCost, isRoot],
    show LowerSeek.seekPC 0x4f2c s = 6 by simp [LowerSeek.seekPC, isRoot]] at *
  have hm := ku.mem
  have ru' : ∀ r, r ∉ TopSeek.scratch → u.getReg r = s.getReg r := fun r h => ku.regs r h
  have x4' : u.getReg .x4 = addr 1 := by rw [x4u]; exact sk.frame
  obtain ⟨a, ra, pa, ch⟩ := LogHeap.Seek.Window.join (cap_window c) pu
    (by rw [x4']; exact span_addr hq)
  have fld : ∀ o, TopSeek.field u o = word s (addr 1) o := fun o => by
    unfold TopSeek.field; rw [x4']; unfold word; rw [mem_get hm]
  have isLive : TopSeek.live u = true := by
    unfold TopSeek.live; rw [fld]; exact bne_iff_ne.mpr live
  rw [show TopSeek.joinPC u = 24 by simp [TopSeek.joinPC, isLive],
    show TopSeek.joinCost u = 9 by simp [TopSeek.joinCost, isLive]] at *
  have hma : a.mem = s.mem := ch.mem.trans hm
  have ra' : ∀ r, r ∉ TopSeek.scratch → a.getReg r = s.getReg r := fun r h =>
    (ch.regs r h).trans (ru' r h)
  have leftq : word s (addr 1) 16 = addr (2*1) := by
    rw [word_at hq, show (BitVec.ofNat 64 16 : Word) = 16 from rfl, fx.left,
      if_pos (show 1 < count .ht2 / 2 by decide), left_val (by decide),
      CapEngine.zext_trunc (by rw [addr_nat (by decide)]; unfold base; omega)]
  have x4a : a.getReg .x4 = addr 1 := by
    rw [ch.frame, if_pos (by simp [isLive]), x4']
  have x9a : a.getReg .x9 = addr (2 + demand s 1 % 2) := by
    rw [ch.drawn, TopSeek.draw, TopSeek.offset, TopSeek.side, fld, fld, leftq]
    exact draw_val (by decide) _
  have x8a : a.getReg .x8 = addr (2 + (1 - demand s 1 % 2)) := by
    rw [ch.partner, TopSeek.other, TopSeek.offset, TopSeek.side, fld, fld, leftq]
    exact other_val (by decide) _
  have x13a : a.getReg .x13 = word s (addr 1) 24 := by rw [ch.step, fld]
  have x14a : a.getReg .x14 = TopSeek.side (word s (addr 1) 24) := by rw [ch.bit, fld]
  have ba : TopSeek.batch a = false := by
    unfold TopSeek.batch; rw [ra' _ (by decide), sk.inv.regs.mode]; rfl
  obtain ⟨t, rtt, ptt, rg⟩ := LogHeap.Seek.Window.range (cap_window c) pa
    (by rw [x8a]; exact span_addr hb) (by rw [x9a]; exact span_addr hc)
  rw [show TopSeek.rowCost a = 9 by simp [TopSeek.rowCost, ba]] at rtt
  rw [show TopSeek.rowPC a = 38 by simp [TopSeek.rowPC, ba]] at ptt
  have hmt : t.mem = s.mem := rg.mem.trans hma
  have rt' : ∀ r, r ∉ TopSeek.scratch → t.getReg r = s.getReg r := fun r h =>
    (rg.regs r h).trans (ra' r h)
  have dl := word_lt s (addr 1) 24
  have dq : (word s (addr 1) 24).toNat = demand s 1 := rfl
  have x20t : t.getReg .x20 = slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2) := by
    rw [rg.drawPtr]
    unfold TopSeek.current TopSeek.startAt TopSeek.displacement
    rw [TopSeek.first_eq, x9a, x13a, word_mem hma, start_word hc fxc, disp_val dl, dq]
    rfl
  have pc38 : t.pc = LogHeads.scanPC .ht2 := by rw [ptt]; rfl
  -- the saved cursor
  have ri := sk.inv.root
  obtain ⟨rs, pre0, i0, post0, e0, cur0⟩ := ri.saved live
  have roomc := (sk.inv.filled _ frc).room
  have roomb := (sk.inv.filled _ frb).room
  have r2 := (sk.inv.filled 2 (frame_two .ht2).1).room
  have r3 := (sk.inv.filled 3 (frame_two .ht2).2).room
  have nc := Geom.slot_nat .ht2 hc (i := demand s 1 / 2) (by omega)
  have hlc := Geom.listNat_high .ht2 hc
  have hlb := Geom.listNat_high .ht2 hb
  have lmc := listNat_mod .ht2 (2 + demand s 1 % 2)
  have lmb := listNat_mod .ht2 (2 + (1 - demand s 1 % 2))
  have valid : accessValid (t.getReg .x20 + 24) 4 = true := by
    rw [x20t]
    refine TopSeek.Span.load (size := 32) ⟨?_, ?_⟩ 24 (by decide) (by decide)
    · unfold slot; rw [nc]; omega
    · unfold slot MEMORY_BYTES; rw [nc]; omega
  have root : t.getReg .x4 = t.getReg .x6 := by
    rw [rg.frame, x4a, rt' _ (by decide), sk.inv.regs.root]
  have cursorV : accessValid (LogHeads.Scan.cur t) 4 = true := by
    unfold LogHeads.Scan.cur; rw [rg.frame, x4a]
    exact (span_addr (show 1 < 1984 by decide)).load 28 (by decide) (by decide)
  have sav : LogHeads.Scan.saved t = cursor s 1 := by
    unfold LogHeads.Scan.saved LogHeads.Scan.cur
    rw [rg.frame, x4a, Root.cursor_ptr]
    unfold LogHeads.Append.pointer
    rw [WordMem.getWord32_eq, mem_get hmt, ← WordMem.getWord32_eq]
  have limitV : LogHeads.Scan.saved t = 0 → accessValid (t.getReg .x8 + 8) 4 = true := fun h =>
    absurd (sav ▸ h) live
  have selE : LogHeads.Scan.selected t = cursor s 1 := by
    unfold LogHeads.Scan.selected; rw [sav, if_neg live]
  obtain ⟨pre, post, e, -, lk⟩ := Root.selected_chain ri rs r2 r3
  unfold Root.sel at lk
  rw [if_neg live] at lk
  have il0 : i0 < used .ht2 s (2 + (1 - demand s 1 % 2)) :=
    Root.chainIdx_lt (show i0 ∈ _ by rw [e0]; simp)
  have sn0 := Root.slot_toNat hb (show i0 ≤ capacity .ht2 _ by omega)
  have cv : accessValid (cursor s 1) 4 = true := by
    rw [cur0]
    apply ShrincsGolfCandidate.S2795.Machine.Base.accessValid_of_nat <;> (try unfold MEMORY_BYTES) <;>
      rw [BitVec.toNat_add, sn0, show (28 : Word).toNat = 28 from rfl] <;> omega
  have hcap : ∀ i ∈ post, i < capacity .ht2 (2 + (1 - demand s 1 % 2)) := fun i hi => by
    have : i ∈ Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
        (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) := by
      rw [e]; exact List.mem_append_right _ hi
    have := (Root.mem_chainIdx this).1; omega
  have chn := Root.chain_of_linked hb _ _ _ hcap cv rfl lk
  rw [← selE] at chn
  obtain ⟨v, k, run, hk, out⟩ := LogHeads.scan_root pc38 valid root cursorV limitV (chn.keep hmt)
  have keepV : ∀ r, r ∉ [Reg.x1, .x16, .x21, .x23] → v.getReg r = t.getReg r := fun r h => by
    have h' : r ∉ LogHeads.Scan.scratch := fun hm => h (by
      unfold LogHeads.Scan.scratch at hm
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl <;> simp)
    rw [out.regs r h']
    cases r <;> first | rfl | exact absurd (by simp) h
  have rgv : Regs v := regs_keep sk.inv.regs (fun x hx => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (keepV _ (by decide)).trans (rt' _ (by decide)))
  have pt : LogHeads.Scan.partner (LogHeads.scanning .ht2 t) =
      LogHeads.Append.pointer s (cursor s 1) := by
    unfold LogHeads.Scan.partner
    rw [show LogHeads.Scan.selected (LogHeads.scanning .ht2 t) = LogHeads.Scan.selected t from rfl, selE]
    unfold LogHeads.Append.pointer
    rw [show (LogHeads.scanning .ht2 t).getWord32 (cursor s 1) = t.getWord32 (cursor s 1) from rfl,
      WordMem.getWord32_eq, mem_get hmt, ← WordMem.getWord32_eq]
  refine ⟨v, k, ((ru.trans ra).trans rtt).trans run, by omega, rgv, ?_, ?_, ?_, ?_, pre, post, e, ?_⟩
  · rw [keepV _ (by decide), rg.frame, x4a]
  · rw [keepV _ (by decide), rg.step, x13a]
  · rw [keepV _ (by decide), rg.side, x14a, TopSeek.side, side_val]; rfl
  · rw [keepV _ (by decide), x20t]
  · cases post with
    | nil =>
      have adv := out.advance (by rw [pt]; exact lk)
      refine Or.inl ⟨rfl, ?_, adv.2.trans hmt⟩
      rw [adv.1, show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
      decide
    | cons i post' =>
      have il := hcap i (by simp)
      have sn := Root.slot_toNat hb (Nat.le_of_lt il)
      have nz : LogHeads.Scan.partner (LogHeads.scanning .ht2 t) ≠ 0 := by
        rw [pt, lk.1]; intro z; have := congrArg BitVec.toNat z
        rw [sn, show (0 : Word).toNat = 0 from rfl] at this
        have := Geom.listNat_low .ht2 (2 + (1 - demand s 1 % 2)); omega
      have pr := out.pair nz
      rw [pt, lk.1] at pr
      refine Or.inr ⟨i, post', rfl, ?_, pr.2.1, ?_⟩
      · rw [pr.1, show (LogHeads.scanning .ht2 t).getReg .x1 = LogHeads.scanPC .ht2 + 4 from rfl]
        decide
      · rw [pr.2.2]
        have cu : LogHeads.Scan.cur (LogHeads.scanning .ht2 t) = addr 1 + 28 := by
          unfold LogHeads.Scan.cur
          rw [show (LogHeads.scanning .ht2 t).getReg .x4 = t.getReg .x4 from rfl, rg.frame, x4a]
        rw [cu]
        exact setWord32_mem_congr hmt _ _

#print axioms root_saved_scan

theorem root_saved_cut (c : CodeAt SignerLog.image 0x4f2c CapEngine.front) (sk : Seek .ht2 1 s)
    (live : cursor s 1 ≠ 0) :
    ∃ k, k ≤ 14 ∧
      ((∃ t, Steps SignerLog.image s ((1+9+9) + k + 4) ((1+9+9) + k + 4) t ∧ Seek .ht2 1 t ∧
          ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s) ∨
       (∃ t pre i post, Steps SignerLog.image s ((1+9+9) + k + (1+3) + 1) ((1+9+9) + k + (1+3) + 1) t ∧
          t.pc = TopSeek.loc 0x4f2c 259 ∧ Regs t ∧ t.getReg .x4 = addr 1 ∧
          Root.chainIdx .ht2 s (2 + (1 - demand s 1 % 2))
            (Root.label s (slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2))) = pre ++ i :: post ∧
          t.getReg .x17 = (if demand s 1 % 2 = 1 then slot .ht2 (2 + (1 - demand s 1 % 2)) i
            else slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)) ∧
          t.getReg .x18 = (if demand s 1 % 2 = 1 then slot .ht2 (2 + demand s 1 % 2) (demand s 1 / 2)
            else slot .ht2 (2 + (1 - demand s 1 % 2)) i) ∧
          (∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
            ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a) ∧
          Inv .ht2 1 false t ∧ ordinary .ht2 t = ordinary .ht2 s ∧ blocks .ht2 t = blocks .ht2 s)) := by
  obtain ⟨v, k, run, hk, rgv, x4v, x13v, x14v, x20v, pre, post0, e0, out⟩ := root_saved_scan c sk live
  refine ⟨k, hk, ?_⟩
  have inner : Inner .ht2 1 := ⟨le_refl _, by decide⟩
  have ex : (false || cursor s 1 != 0) = true := by
    rw [Bool.false_or]; exact bne_iff_ne.mpr live
  rcases out with ⟨_, pv, hv⟩ | ⟨i, post, rfl, pv, x16v, hv⟩
  · obtain ⟨t, rt4, pt, wr, -⟩ := LogHeap.Seek.Window.advance (cap_window c) pv
      (by rw [x4v]; exact span_addr (by decide))
    refine Or.inl ⟨t, run.trans rt4, ?_⟩
    have sa : TopSeek.stateAddr v = addr 1 + 24 := by unfold TopSeek.stateAddr; rw [x4v]
    have keepE : ∀ a, a ≠ addr 1 + 24 → t.getMem a = s.getMem a := fun a h => by
      rw [wr.keep a (by rw [sa]; exact h), mem_get hv]
    have st := wr.stored
    rw [sa] at st
    obtain ⟨w24, w28⟩ := step_word st
    unfold TopSeek.incWord at w24 w28
    rw [(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1, x13v] at w24
    rw [(WordMem.extractWord32_replaceWord32_same _ _).2] at w28
    have cnt := sk.inv.counts 1 inner
    have f0 := (sk.inv.filled 2 (frame_two .ht2).1).room
    have f1 := (sk.inv.filled 3 (frame_two .ht2).2).room
    have dr := demand_room (show 1 < 992 by decide) ex (by simpa using cnt) f0 f1
    have hi := Geom.listNat_high .ht2 (show 2*1 < 1984 by decide)
    have dq : (word s (addr 1) 24).toNat = demand s 1 := rfl
    have hdem : demand t 1 = demand s 1 + 1 := by
      unfold demand
      rw [w24, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, dq,
        show (1 : Word).toNat = 1 from rfl]
      omega
    have hcur : cursor t 1 = 0 := by unfold cursor; rw [w28]; rfl
    have rgt : Regs t := regs_keep rgv (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact wr.regs _ (by decide))
    exact seek_of_root_advance sk.inv ex keepE hdem hcur (by rw [pt]; rfl)
      (by rw [wr.frame, x4v]) rgt
  · obtain ⟨u, ro, pu, ku, x4u, x17u, x18u⟩ := root_order c pv
    obtain ⟨t, rp, pt, sm⟩ := CapEngine.root_pair c pu
    have m2 : demand s 1 % 2 < 2 := Nat.mod_lt _ (by decide)
    have rsame : ∀ r, t.getReg r = u.getReg r := sm.1
    have x4t : t.getReg .x4 = addr 1 := by rw [rsame, x4u, x4v]
    have x6t : t.getReg .x6 = addr 1 := by rw [rsame, ku.regs _ (by decide)]; exact rgv.root
    have x4u' : u.getReg .x4 = addr 1 := by rw [x4u, x4v]
    have x6u : u.getReg .x6 = addr 1 := by rw [ku.regs _ (by decide)]; exact rgv.root
    rw [x4u', x6u, beq_self_eq_true, if_pos rfl] at pt
    have ht : ∀ a, t.getMem a = (s.setWord32 (addr 1 + 28)
        ((slot .ht2 (2 + (1 - demand s 1 % 2)) i + 28).truncate 32)).getMem a := fun a => by
      rw [sm.2, mem_get ku.mem]; unfold MachineState.getMem; rw [hv]
    have r2 := (sk.inv.filled 2 (frame_two .ht2).1).room
    have r3 := (sk.inv.filled 3 (frame_two .ht2).2).room
    have rs := (sk.inv.root.saved live).1
    have side : (v.getReg .x14 != 0) = decide (demand s 1 % 2 = 1) := by
      rw [x14v]
      rcases Nat.mod_two_eq_zero_or_one (demand s 1) with m | m <;> rw [m] <;> decide
    refine Or.inr ⟨t, pre, i, post, (run.trans ro).trans rp, pt, ?_, by rw [rsame, x4u'], e0, ?_, ?_, ht, ?_⟩
    · exact regs_keep rgv (fun x hx => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (rsame _).trans (ku.regs _ (by decide)))
    · rw [rsame, x17u, side, x16v, x20v, BitVec.add_sub_cancel]
      by_cases h : demand s 1 % 2 = 1 <;> simp [h]
    · rw [rsame, x18u, side, x16v, x20v, BitVec.add_sub_cancel]
      by_cases h : demand s 1 % 2 = 1 <;> simp [h]
    · exact offer_stop sk.inv ex rs e0 ht (by
        exact regs_keep rgv (fun x hx => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            exact (rsame _).trans (ku.regs _ (by decide))))

#print axioms root_saved_cut

end Alias29.U2752.LogCap.View
