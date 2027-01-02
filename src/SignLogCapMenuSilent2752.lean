import SignLogCapMenuKey2752

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1200000

section
open Signer.MenuMiss (quarter)
open Signer.MenuChain (Done)
variable {s t entry : MachineState} {q : Hash} {key : Key} {hdr : Word}

theorem Retained.live (keep : Retained s t) (live : key.live s) : key.live t := by
  unfold Key.live
  rw [keep _ key.slot live 56 (by decide)]
  exact live

theorem Key.linked_keep (links : key.linked entry s)
    (word : t.getMem (key.addr+48) = s.getMem (key.addr+48))
    (keep : Retained s t) : key.linked entry t := by
  cases key with
  | quarterKey o b e n =>
    simp only [linked]
    rw [show t.getMem (quarter o b e n + 48) = _ from word]
    exact links
  | halfKey o b k =>
    refine ⟨?_,?_⟩
    · unfold Signer.MenuMiss.Points
      rw [show t.getMem (Signer.MenuMiss.links o b k) = _ from word]
      exact links.1
    · intro e
      obtain ⟨small,flag⟩ := links.2 e
      exact ⟨small,keep.live (key := .quarterKey o b e ⟨_,small⟩) flag⟩

theorem Key.valid_keep (data : key.valid q entry s) (live : key.live s)
    (keep : Retained s t) : key.valid q entry t := by
  refine ⟨?_,linked_keep data.2 (keep _ key.slot live 48 (by decide)) keep⟩
  rw [keep _ key.slot live 48 (by decide)]
  exact data.1.keep keep key.slot live

theorem CacheOK.keep (ok : CacheOK q entry s) (keep : Retained s t)
    (old : ∀ k : Key, k.live t → k.live s) : CacheOK q entry t :=
  fun k act h => Key.valid_keep (ok k act (old k h)) (old k h) keep

theorem CacheOK.fill (ok : CacheOK q entry s) (cold : ¬ key.live s)
    (links : key.linked entry s) (done : Done s t hdr key.addr (key.value q entry)) :
    CacheOK q entry t ∧ key.live t ∧ Retained s t := by
  have zero : s.getMem (key.addr+56) = 0 := Classical.byContradiction cold
  have keep := retained_cold done key.slot zero
  have fresh : key.live t := by unfold Key.live; rw [done.flag]; decide
  refine ⟨?_,fresh,keep⟩
  intro other act live
  by_cases same : other.addr = key.addr
  · have idEq := Key.unique same
    subst other
    refine ⟨⟨done.root,done.mark,rfl⟩,?_⟩
    exact Key.linked_keep links done.links keep
  · have diff : other.addr.toNat ≠ key.addr.toNat :=
      fun e => same (BitVec.eq_of_toNat_eq e)
    have h₁ := other.slot
    have h₂ := key.slot
    unfold CacheSlot at h₁ h₂
    have off : (56 : Word).toNat = 56 := rfl
    have addr : (other.addr+56).toNat = other.addr.toNat+56 := by
      rw [BitVec.toNat_add_of_lt (by omega),off]
    have old : other.live s := by
      unfold Key.live at live
      rw [done.frame _ (Or.inr (by omega)) (by omega)] at live
      exact live
    exact Key.valid_keep (ok other act old) old keep
end

section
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
end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
