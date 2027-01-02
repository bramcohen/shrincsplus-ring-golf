import SignLogA5RingSerial2752

/-! Numeric bounds at the two selected serials of each row.
See SignLogA5RingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogCharge (Tags siblingTag guardTag)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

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

#print axioms InRange.move
#print axioms RowInput.setup
#print axioms rowBounds
#print axioms rangeZero
#print axioms rangeSucc
#print axioms RangeResult.copy
end Alias29.U2752.Signer.Scan.RingRows.Twin
