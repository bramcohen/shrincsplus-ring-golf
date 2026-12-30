import SignLogCapMenuKeep2752

/-! See docs/reduction/SignLogCapChildMenu2752.md, "Cache and packet". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Silent (s t : MachineState) : Prop where
  keep : Retained s t
  flags : ∀ p : Word, CacheSlot p → t.getMem (p+56) = s.getMem (p+56)

variable {s t u entry : MachineState} {p : Word} {q : Hash}

theorem Retained.trans (first : Retained s t) (second : Retained t u) : Retained s u := by
  intro x hx live i hi
  have flag : t.getMem (x+56) ≠ 0 := by rw [first _ hx live 56 (by decide)]; exact live
  exact (second x hx flag i hi).trans (first x hx live i hi)

theorem Silent.trans (a : Silent s t) (b : Silent t u) : Silent s u :=
  ⟨a.keep.trans b.keep,fun x hx => (b.flags x hx).trans (a.flags x hx)⟩

theorem Silent.cache (a : Silent s t) (ok : CacheOK q entry s) : CacheOK q entry t := by
  apply ok.keep a.keep
  intro k old
  unfold Key.live at old
  rw [a.flags _ k.slot] at old
  exact old

theorem Silent.same (mem : t.mem = s.mem) : Silent s t :=
  ⟨fun _ _ _ _ _ => congrFun mem _,fun _ _ => congrFun mem _⟩

theorem Silent.outside (mem : ∀ x : Word, 0x80000 ≤ x.toNat → x.toNat < 0x100000 →
    t.getMem x = s.getMem x) : Silent s t := by
  have keep (x : Word) (hx : CacheSlot x) (i : Word) (hi : i.toNat < 64) :
      t.getMem (x+i) = s.getMem (x+i) := by
    unfold CacheSlot at hx
    apply mem <;> rw [BitVec.toNat_add_of_lt (by omega)] <;> omega
  exact ⟨fun x hx _ => keep x hx,fun x hx => keep x hx 56 (by decide)⟩

theorem Silent.link (slot : CacheSlot p) (cold : s.getMem (p+56) = 0)
    (change : ∀ z : Word, z ≠ p+48 → t.getMem z = s.getMem z) : Silent s t := by
  have a : (48 : Word).toNat = 48 := rfl
  have b : (56 : Word).toNat = 56 := rfl
  unfold CacheSlot at slot
  constructor
  · intro x hx live i hi
    have ne : x.toNat ≠ p.toNat := by
      intro same
      rw [BitVec.eq_of_toNat_eq same] at live
      exact live cold
    unfold CacheSlot at hx
    apply change
    intro same
    have eq := congrArg BitVec.toNat same
    rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at eq
    omega
  · intro x hx
    unfold CacheSlot at hx
    apply change
    intro same
    have eq := congrArg BitVec.toNat same
    rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at eq
    omega

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
