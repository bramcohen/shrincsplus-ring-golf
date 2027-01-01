import SignLogA5DirectoryMoves2752

/-! See SignLogA5Directory2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (Buckets)
open Stores.Owner.Heap (headPtr)
open Alias29.U2752.LogHeads (cells cell)
open Alias29.U2752.LogHeads.Append (Chain pointer)
variable {A c e : ℕ → ℕ} {x y q : Word} {xs : List Word}
  {items : Fin 128 → List Word} {ends : Fin 128 → Word}

open Stores.Owner.LogRows (Appended appending committed committed_update)
open Alias29.U2752.LogHeads.Append (loaded)
variable {tag : Fin 128}

theorem Directory.insert (dir : Directory A c s t) (space : Spacing h s)
    (lay : Layout h A c s) (child : j = 2 ∨ j = 3) (entry : AtAppend h c s j tag)
    (table : Buckets s t (cells (headPtr s j)) items ends)
    (live : ∀ i, ∀ x ∈ items i, At A c j x) (keys : Keyed s items)
    (fresh : Stores.Owner.LogRows.rootTag (s.getMem (s.getReg .x8)) = tag)
    (preserve : ∀ k, k = 2 ∨ k = 3 → ∀ x, At A (bump c j 1) k x → u.getMem x = s.getMem x)
    (help : HeapOnly s u)
    (out : Appended (Alias29.U2752.LogHeads.Append.loaded (appending h s)) (Alias29.U2752.LogHeads.Append.loaded (appending h t)) u v (ends tag) (items tag))
    (changed : Buckets u v (cells (headPtr s j))
      (fun i => if i = tag then items tag ++ [s.getReg .x8] else items i)
      (fun i => if i = tag then s.getReg .x8+28 else ends i)) :
    Directory A (bump c j 1) u v := by
  intro k other
  have size : 3 < h.count := by cases h <;> decide
  have head : headPtr u k = headPtr s k := help.update.field (show k < 128 by omega) 8 (.inl rfl)
  have more (m : ℕ) : c m ≤ bump c j 1 m := by unfold bump; split <;> omega
  have move (m : ℕ) (row : m = 2 ∨ m = 3) (i : Fin 128) (x : Word)
      (live : At A (bump c j 1) m x)
      (key : Stores.Owner.LogRows.rootTag (s.getMem x) = i) :
      At A (bump c j 1) m x ∧ Stores.Owner.LogRows.rootTag (u.getMem x) = i :=
    ⟨live,by rw [preserve m row x live,key]⟩
  rw [head]
  by_cases ne : k = j
  · subst k
    refine ⟨_,_,changed,?_⟩
    suffices good : ∀ i, ∀ x ∈ (if i = tag then items tag ++ [s.getReg .x8] else items i),
        At A (bump c j 1) j x ∧ Stores.Owner.LogRows.rootTag (u.getMem x) = i from
      ⟨fun i x hx => (good i x hx).1,fun i x hx => (good i x hx).2⟩
    intro i x hx
    by_cases eq : i = tag
    · subst i
      rw [if_pos rfl,List.mem_append,List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact move j child tag x ((live tag x old).more (more j)) (keys tag x old)
      · refine move j child tag _ ⟨c j,by unfold bump; simp,?_⟩ fresh
        rw [entry.addr]
        exact lay.address (by omega) (by omega) le_rfl
    · rw [if_neg eq] at hx
      exact move j child i x ((live i x hx).more (more j)) (keys i x hx)
  · obtain ⟨lists,last,b,used,oldKeys⟩ := dir k other
    have keep := space.opposite lay.inv child other (Ne.symm ne) (table.left tag) (table.right tag)
      (fun x hx => (live tag x hx).index lay child) b
      (fun i x hx => (used i x hx).index lay other) out
    exact ⟨_,_,keep,fun i x hx => (used i x hx).more (more k),
      fun i x hx => (move k other i x ((used i x hx).more (more k)) (oldKeys i x hx)).2⟩

theorem saveAway (a : AtSave h s j n) (hi : j < 128) (z : Word) (hz : 0x104000 ≤ z.toNat) :
    (committed h s).getMem z = s.getMem z := by
  have loc := Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.frame_nat hi
  have off : (4 : Word).toNat = 4 := rfl
  have addr : (alignToDword (s.getReg .x4+4)).toNat < 0x103000 := by
    rw [a.node,alignToDword_toNat,BitVec.toNat_add_of_lt (by omega)]
    omega
  change (s.setWord32 (s.getReg .x4+4) ((s.getReg .x8+32).truncate 32)).getMem z = _
  rw [setWord32_eq,MachineState.getMem_setMem_ne (by rintro rfl; omega)]

theorem Directory.afterSave (dir : Directory A (bump c j 1) u v)
    (child : j = 2 ∨ j = 3) (inv : Inventory h u c)
    (l : AtSave h u j (c j)) (r : AtSave h v j (c j))
    (layout : Layout h A (bump c j 1) (committed h u)) :
    Directory A (bump c j 1) (committed h u) (committed h v) := by
  intro k other
  have size : 3 < h.count := by cases h <;> decide
  have bound : j < 128 := by omega
  have f := committed_update (inv.cells j (by omega) (by omega)) bound l.node l.addr l.room
  have head : headPtr (committed h u) k = headPtr u k :=
    f.field (show k < 128 by omega) 8 (.inl rfl)
  obtain ⟨lists,last,table,live,keys⟩ := dir k other
  rw [← head] at table
  exact ⟨_,_,moveTable table live (.high layout other (saveAway l bound))
    (.high layout other (saveAway r bound)),live,fun i x hx => by
      rw [(Reads.high layout other (saveAway l bound)).low x (live i x hx)]
      exact keys i x hx⟩

#print axioms Directory.insert
#print axioms saveAway
#print axioms Directory.afterSave
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
