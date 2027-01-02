import SignLogA5RingWrites2752

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
variable {s t u v : MachineState} {b j n i d : ℕ}

structure SerialResult (s u : MachineState) (b j n : ℕ) : Prop where
  radix : u.getReg .x3 = 131
  keep : Preserves s u
  path : ∀ k, k ≤ n → w (b+256*k) = s.getReg .x29 → Bounded (j+1) u
  guard : ∀ k, k ≤ n → w (b+256*k) = s.getReg .x31 → Bounded 0 u

def SerialRun (s u : MachineState) (b n : ℕ) : Prop :=
  ∀ j, j ≤ 45 → s.getReg .x30 = slot j →
    (j = 45 → w (b+256*34) ≠ s.getReg .x29) →
    SerialBound j n s → SerialResult s u b j n

theorem serialZero (turn : Turn s t) (serial : s.getReg .x28 = w (b+256*0)) :
    SerialRun s t b 0 := by
  intro j hj path skip bound
  obtain ⟨out,keep,p,g⟩ := turn.bounded bound hj path (fun _ h => absurd h (by decide))
  refine ⟨out.last,keep,?_,?_⟩
  · intro k hk e
    rw [show k = 0 by omega] at e
    exact p (serial.trans e)
  · intro k hk e
    rw [show k = 0 by omega] at e
    exact g (serial.trans e)

theorem serialSucc (turn : Turn s t) (serial : s.getReg .x28 = w (b+256*(n+1)))
    (hold : Hold s u) (off : LogCharge.OffPacket t u)
    (call : ∀ j, SerialBound j (n+1) t → SerialBound j n u)
    (tail : SerialRun u v b n) : SerialRun s v b (n+1) := by
  intro j hj path skip bound
  obtain ⟨out,keep,p,g⟩ := turn.bounded bound hj path (by
    intro top num
    rw [serial,num]
    exact skip top)
  have next := tail j hj ((hold.reg .x30 (by decide)).trans path)
    (by rw [hold.reg .x29 (by decide)]; exact skip) (call j out)
  have last := (Preserves.frame (s := t) (t := u) (fun q h _ => off q (by omega))).trans next.keep
  refine ⟨next.radix,keep.trans last,?_,?_⟩
  · intro k hk e
    by_cases eq : k = n+1
    · subst k; exact last _ (by omega) (p (serial.trans e))
    · exact next.path k (by omega) (e.trans (hold.reg .x29 (by decide)).symm)
  · intro k hk e
    by_cases eq : k = n+1
    · subst k; exact last _ (by decide) (g (serial.trans e))
    · exact next.guard k (by omega) (e.trans (hold.reg .x31 (by decide)).symm)

theorem saveBounds (site : Site d j i n s) (hi : i < width d j) :
    Preserves s (save.res.toState s) := by
  apply Preserves.frame
  intro q lo up
  have large : 0xa8000 ≤ (s.getReg .x20).toNat ∧ (s.getReg .x20).toNat < 0x100000 := by
    have lim := hi.trans_le (width_max d j)
    rw [site.dst,w,BitVec.toNat_ofNat,buffer]
    split <;> omega
  change painted s (s.getReg .x20) q = s.getMem q
  unfold painted
  split_ifs <;> first | rfl | (subst q; simp only [BitVec.toNat_add,
    show (16 : Word).toNat = 16 by rfl, show (8 : Word).toNat = 8 by rfl,
    show (0 : Word).toNat = 0 by rfl] at up; omega)

structure ColumnInput (d j : ℕ) (s : MachineState) : Prop where
  pair : s.getReg .x31 = 0 → s.getReg .x3 = 131
  seed : s.getReg .x31 ≠ 0 → j = 45
  skip : j = 45 → ∀ i, i < width d j → w (initial i j+256*34) ≠ s.getReg .x29

structure ColumnsBound (s t : MachineState) (i j n : ℕ) : Prop where
  keep : Preserves s t
  radix : 0 < i → t.getReg .x3 = 131
  path : ∀ c, c < i → ∀ k, k ≤ n → w (initial c j+256*k) = s.getReg .x29 → Bounded (j+1) t
  guard : ∀ c, c < i → ∀ k, k ≤ n → w (initial c j+256*k) = s.getReg .x31 → Bounded 0 t

theorem columnsZero (s : MachineState) (j n : ℕ) : ColumnsBound s s 0 j n :=
  ⟨fun _ _ h => h,fun h => False.elim (by omega),fun _ h => False.elim (by omega),
    fun _ h => False.elim (by omega)⟩

theorem columnsSucc (hj : j ≤ 45) (prev : ColumnsBound s t i j n)
    (want : t.getReg .x29 = s.getReg .x29) (guard : t.getReg .x31 = s.getReg .x31)
    (next : SerialResult t u (initial i j) j n) : ColumnsBound s u (i+1) j n := by
  refine ⟨prev.keep.trans next.keep,fun _ => next.radix,?_,?_⟩
  · intro c hc k hk hit
    by_cases eq : c = i
    · subst c; exact next.path k hk (hit.trans want.symm)
    · exact next.keep _ (by omega) (prev.path c (by omega) k hk hit)
  · intro c hc k hk hit
    by_cases eq : c = i
    · subst c; exact next.guard k hk (hit.trans guard.symm)
    · exact next.keep _ (by decide) (prev.guard c (by omega) k hk hit)
end

section
open LogCharge (Tags siblingTag guardTag)
variable {s t u v : MachineState} {d j k : ℕ}

theorem InRange.move (ok : InRange d s) (f : Frame s t) : InRange d t := by
  have safe (m : ℕ) (hm : m ≤ 45) : Safe (addr m) := by
    right; right; right; left
    simp only [addr,w,BitVec.toNat_ofNat]
    omega
  constructor
  · intro m lo hi
    rw [f _ (safe m hi)]
    exact ok.sibling m lo hi
  · intro m lo hi
    rw [f _ (safe m hi),f.degree_eq hi]
    exact ok.digit m lo hi
  · rw [f _ (safe 45 le_rfl)]
    exact ok.owner
  · change (extractByte (t.getMem 5160) 6).toNat ≤ 22
    rw [f _ (by decide : Safe 5160)]
    exact ok.guard

structure RowInput (d j : ℕ) (s : MachineState) : Prop where
  ok : InRange d s
  last : LastDigit s
  radix : j ≠ 45 → s.getReg .x3 = 131

theorem RowInput.setup (input : RowInput d j s) (tags : Tags j s t) :
    ColumnInput d j t := by
  refine ⟨fun zero => tags.radix.trans (input.radix (fun e => tags.seed e zero)),?_,?_⟩
  · intro nz
    by_contra ne
    exact nz (tags.guard.trans (if_neg ne))
  · intro eq i hi
    subst j
    rw [tags.want]
    exact input.last.omit34 input.ok hi

structure RowResult (s t : MachineState) (j : ℕ) : Prop where
  keep : Preserves s t
  radix : t.getReg .x3 = 131
  path : Bounded (j+1) t
  guard : j = 45 → Bounded 0 t

theorem rowBounds (input : RowInput d j s) (lo : 2 ≤ j) (hi : j ≤ 45)
    (tags : Tags j s t) (before : t.mem = s.mem) (after : v.mem = u.mem)
    (rad : v.getReg .x3 = u.getReg .x3)
    (body : ColumnsBound t u (width d j) j (degree s j)) : RowResult s v j := by
  have first : Preserves s t := .frame (fun a _ _ => congrFun before a)
  have last : Preserves u v := .frame (fun a _ _ => congrFun after a)
  refine ⟨first.trans (body.keep.trans last),rad.trans (body.radix (width_pos _ _)),?_,?_⟩
  · apply last (j+1) (by omega)
    apply body.path _ (input.ok.sibling j lo hi) _ (input.ok.digit j lo hi)
    rw [tags.want,siblingTag,serial]
  · intro eq
    subst j
    apply last 0 (by decide)
    apply body.guard _ input.ok.owner ((s.getByte 5166).toNat+13)
    · change (s.getByte 5166).toNat+13 ≤ 35
      have := input.ok.guard
      omega
    · rw [tags.guard,if_pos rfl,guardTag,guard_serial]

structure RangeResult (s t : MachineState) (k : ℕ) : Prop where
  keep : Preserves s t
  path : ∀ m, 2 ≤ m → m ≤ k+1 → Bounded (m+1) t
  guard : k = 44 → Bounded 0 t

theorem rangeZero (s : MachineState) : RangeResult s s 0 :=
  ⟨fun _ _ old => old,fun m lo hi => False.elim (by omega),fun e => absurd e (by decide)⟩

theorem rangeSucc (hk : k+1 ≤ 44) (first : RowResult s t (k+1+1))
    (last : RangeResult t u k) : RangeResult s u (k+1) := by
  refine ⟨first.keep.trans last.keep,?_,fun eq => last.keep 0 (by decide) (first.guard (by omega))⟩
  intro m lo hi
  by_cases top : m = k+1+1
  · subst m; exact last.keep (k+1+1+1) (by omega) first.path
  · exact last.path m lo (by omega)

theorem RangeResult.copy (r : RangeResult s t 44) : CopyBounds t := by
  refine ⟨r.guard rfl,?_⟩
  intro m lo hi
  have f := r.path m lo hi
  rw [Bounded,cellSlot] at f
  exact f
end

#print axioms RangeResult.copy
end Alias29.U2752.Signer.Scan.RingRows.Twin
