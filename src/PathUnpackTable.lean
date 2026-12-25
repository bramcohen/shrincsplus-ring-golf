import PathUnpackStores
import OutputStores2752

/-! Read the fields in any order, at most once per destination.
Only sibling limbs are overwritten. In particular the high digit for
a later slot cannot be changed by earlier stores. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

structure Field where
  p : Nat
  n : Nat
  inside : p+n ≤ 22016
  wide : 64 < n
  narrow : n < 128

abbrev Layout := Fin 36 → Field

def blocks (l : Layout) (ks : List (Fin 36)) : Code :=
  ks.flatMap fun (i : Fin 36) => code i.val (l i).p (l i).n

theorem cons (l : Layout) (i : Fin 36) (ks : List (Fin 36)) :
    blocks l (i :: ks) = code i (l i).p (l i).n ++ blocks l ks := by
  rw [blocks,List.flatMap_cons]; rfl

def sibling (l : Layout) (z : Bytes 2752) (s : MachineState) (a : Nat) (i : Fin 36) :=
  node z (l i).p (l i).n (s.getMem (cell a i 32))

structure Saved (t : MachineState) (a k : Nat) (x : BitVec 129) : Prop where
  low : t.getMem (cell a k 16) = x.extractLsb' 0 64
  mid : t.getMem (cell a k 24) = x.extractLsb' 64 64
  bit : t.getMem (cell a k 32) = BitVec.ofNat 64 (PathMerge.high x)

/-- Unaligned addresses are covered by the frame too. -/
def Outside (a : Nat) (w : Word) (i : Fin 36) :=
  w ≠ cell a i 16 ∧ w ≠ cell a i 24 ∧ w ≠ cell a i 32

variable {s t : MachineState} {a o : Nat} {i j : Fin 36} {z : Bytes 2752}
  {x : BitVec 129} {l : Layout} {ks : List (Fin 36)} {im : Image}

theorem other (area : Area a) (ne : i ≠ j) (ho : o ≤ 32) : Outside a (cell a i o) j := by
  have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
  have diff (u : Nat) (b : u ≤ 32) : cell a i o ≠ cell a j u := by
    intro eq
    have e := congrArg BitVec.toNat eq
    rw [area.val i.isLt ho,area.val j.isLt b] at e
    omega
  exact ⟨diff _ (by decide),diff _ (by decide),diff _ le_rfl⟩

theorem Written.input (out : Written s t a i x) (area : Area a) (hz : readBuffer s 80 2752 = z) :
    readBuffer t 80 2752 = z := by
  apply (Pack.read_iff t 80 344 z (by decide) (by decide)).mpr
  intro j hj
  have diff (u : Nat) (b : u ≤ 32) : Pack.addr 80 j ≠ cell a i u := by
    intro eq
    have e := congrArg BitVec.toNat eq
    rw [Pack.addr_nat (by decide) hj,area.val i.isLt b] at e
    have := area.start
    omega
  rw [out.keep _ (diff _ (by decide)) (diff _ (by decide)) (diff _ le_rfl)]
  exact (Pack.read_iff s 80 344 z (by decide) (by decide)).mp hz j hj

structure Table (s t : MachineState) (a : Nat) (ks : List (Fin 36)) (l : Layout)
    (z : Bytes 2752) : Prop where
  input : readBuffer t 80 2752 = z
  saved : ∀ i ∈ ks, Saved t a i (sibling l z s a i)
  keep : ∀ w, (∀ i ∈ ks, Outside a w i) → t.getMem w = s.getMem w

theorem expand (hc : CodeAt im s.pc (blocks l ks)) (area : Area a) (distinct : ks.Nodup)
    (hz : readBuffer s 80 2752 = z) (base : s.getReg .x18 = BitVec.ofNat 64 a)
    (origin : s.getReg .x21 = 1024#64) :
    ∃ t, Run im s t (blocks l ks) ∧ Table s t a ks l z := by
  induction ks generalizing s with
  | nil => exact ⟨s,⟨.refl _,by simp [blocks],fun _ _ => rfl⟩,
      hz,fun _ hi => False.elim (List.not_mem_nil hi),fun _ _ => rfl⟩
  | cons i ks ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp distinct
    rw [cons] at hc ⊢
    obtain ⟨v,run,out⟩ := unpack (first hc) area i.isLt hz (l i).inside (l i).wide
      (l i).narrow base origin
    obtain ⟨t,more,result⟩ := ih (run.next hc) nodup (out.input area hz)
      ((run.regs .x18 (by decide)).trans base) ((run.regs .x21 (by decide)).trans origin)
    refine ⟨t,run.trans more,result.input,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · have keep (o : Nat) (ho : o ≤ 32) : t.getMem (cell a j o) = v.getMem (cell a j o) :=
          result.keep _ fun y hy => other area (by rintro rfl; exact notin hy) ho
        exact ⟨(keep 16 (by decide)).trans out.low,(keep 24 (by decide)).trans out.mid,
          (keep 32 le_rfl).trans out.bit⟩
      · obtain ⟨h₁,h₂,h₃⟩ := other area (i := j) (j := i)
          (by rintro rfl; exact notin h) (o := 32) le_rfl
        have eq : sibling l z s a j = sibling l z v a j := by
          unfold sibling
          rw [out.keep _ h₁ h₂ h₃]
        rw [eq]
        exact result.saved _ h
    · intro w away
      obtain ⟨h₁,h₂,h₃⟩ := away i (by simp)
      exact (result.keep w (fun j hj => away j (List.mem_cons_of_mem i hj))).trans
        (out.keep w h₁ h₂ h₃)

theorem length (l : Layout) (ks : List (Fin 36)) : (blocks l ks).length ≤ 21*ks.length := by
  induction ks with
  | nil => simp [blocks]
  | cons i ks ih =>
    rw [cons]
    rw [List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (size _ _ _)

#print axioms expand
#print axioms length
end Alias29.U2752.PathUnpack
