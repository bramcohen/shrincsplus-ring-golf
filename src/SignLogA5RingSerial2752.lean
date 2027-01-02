import SignLogA5RingWrites2752

/-! Assembly rules for bounded writes. See SignLogA5RingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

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

#print axioms serialZero
#print axioms serialSucc
#print axioms saveBounds
#print axioms columnsZero
#print axioms columnsSucc
end Alias29.U2752.Signer.Scan.RingRows.Twin
