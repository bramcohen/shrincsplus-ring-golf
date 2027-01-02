import SignPathCursor
import SignOwnerTable
import Wire2752Sig

/-! Pointwise correspondence between the seven materialized halfword
rows and the four verifier profiles in wire order. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3 (word dst)
open Lower (Layer byLayer)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- Zero-based walk index to zero-based wire index, used at n < 36. -/
def slot (n : Nat) : Fin 36 := ⟨35-n, by omega⟩

def addr (i : Fin 36) := word (0x70000 + 24*(144+i.val))

theorem dst_eq {n : Nat} (hn : n < 36) : dst (n+1) = addr (slot n) := by
  unfold dst addr slot
  congr 1
  dsimp only
  omega

theorem slot_inverse (i : Fin 36) : slot (35-i.val) = i := by
  apply Fin.ext
  simp only [slot]
  omega

theorem slot_unique {n m : Nat} (hn : n < 36) (hm : m < 36) (eq : slot n = slot m) :
    n = m := by
  have h : 35-n = 35-m := congrArg Fin.val eq
  omega

theorem layout : ∀ k : Fin 4, ∀ i : Fin 36,
    (Wire.layout k).getD (144+i.val) (0,0) = (104, Verifier.pathRadix (Wire.pathMod k i)) := by
  decide +kernel

/-- The five adjacent intervals exhaust all wire slots. The owner
interval comes from the one selected row among heights 4, 5 and 6. -/
theorem cover (k : Fin 4) (i : Fin 36) :
    (∃ q, q < topCount k ∧ slot q = i) ∨
    (∃ l q, q < count k l ∧ slot (start k l + q) = i) ∨
    (∃ q, q ≤ OwnerPath.top (owner k) ∧ slot (ownerStart k + q) = i) := by
  let n := 35-i.val
  have h : slot n = i := slot_inverse i
  by_cases a : n < topCount k
  · exact .inl ⟨n,a,h⟩
  by_cases b : n < start k .ht1
  · refine .inr (.inl ⟨.ht2, n-start k .ht2, ?_, ?_⟩)
    · change n - topCount k < 8
      change n < topCount k + 8 at b
      omega
    · rwa [Nat.add_sub_of_le (show start k .ht2 ≤ n from Nat.le_of_not_gt a)]
  by_cases c : n < start k .ht0
  · refine .inr (.inl ⟨.ht1, n-start k .ht1, ?_, ?_⟩)
    · change n < start k .ht1 + count k .ht1 at c
      omega
    · rwa [Nat.add_sub_of_le (Nat.le_of_not_gt b)]
  by_cases d : n < ownerStart k
  · refine .inr (.inl ⟨.ht0, n-start k .ht0, ?_, ?_⟩)
    · change n - start k .ht0 < 8
      change n < start k .ht0 + 8 at d
      omega
    · rwa [Nat.add_sub_of_le (Nat.le_of_not_gt c)]
  refine .inr (.inr ⟨n-ownerStart k, ?_, ?_⟩)
  · have endEq := total k
    unfold OwnerPath.height at endEq
    unfold n
    omega
  · rwa [Nat.add_sub_of_le (Nat.le_of_not_gt d)]

variable {s : MachineState} {k : Fin 4} {q : Nat} {l : Layer}

private theorem top_alignment : ∀ k : Fin 4, ∀ q : Fin 7, q.val < topCount k →
    Wire.pathMod k (slot q.val) =
      if topCount k-(q.val+1) = 0 then 1 else PathData.val 3 (q.val+1) := by
  decide +kernel

private theorem lower_alignment (l : Layer) : ∀ k : Fin 4, ∀ q : Fin 9, q.val < count k l →
    Wire.pathMod k (slot (start k l + q.val)) =
      if l = .ht1 ∧ count k l-(q.val+1) = 0 then 1 else PathData.val (byLayer l 2 1 0) q.val := by
  cases l <;> decide +kernel

theorem owner_alignment : ∀ k : Fin 4, ∀ q : Fin 6, q.val ≤ OwnerPath.top (owner k) →
    Wire.pathMod k (slot (ownerStart k + q.val)) = OwnerPath.modulus (owner k) q.val := by
  decide +kernel

theorem top_modulus (table : PathData.Table s) (hq : q < topCount k) :
    HT3.modulus s q (topCount k-(q+1)) = word (Wire.pathMod k (slot q)) := by
  have lim : q < 7 := lt_of_lt_of_le hq (Nat.sub_le _ _)
  have get := table 3 (by decide) (q+1) (by change q+1 < 8; omega)
  have eq : HT3.modAt s q = word (PathData.val 3 (q+1)) := by
    unfold HT3.modAt HT3.tab
    rw [show 0xffb362+2*q = PathData.addr 3 (q+1) by unfold PathData.addr; omega,get]
    interval_cases q <;> decide
  rw [HT3.modulus, top_alignment k ⟨q,lim⟩ hq, eq]
  split <;> rfl

theorem lower_modulus (table : PathData.Table s) (hq : q < count k l) :
    Lower.modulus l s q (count k l-(q+1)) =
      word (Wire.pathMod k (slot (start k l+q))) := by
  let j := byLayer l 2 1 0
  have lim : q < byLayer l 8 9 8 := by
    cases l <;> simp only [count,byLayer] at * <;> omega
  have q9 : q < 9 := by cases l <;> simp only [byLayer] at lim <;> omega
  have len : (PathData.row j).length = byLayer l 8 9 8 := by cases l <;> rfl
  have get := table j (by unfold j; cases l <;> decide) q (by rw [len]; exact lim)
  have eq : Lower.modAt l s q = word (PathData.val j q) := by
    unfold Lower.modAt Lower.tab
    rw [show Lower.modBase l + 2*q = PathData.addr j q by cases l <;> rfl,get]
    unfold j
    cases l <;> simp only [byLayer] at lim <;> interval_cases q <;> decide
  rw [Lower.modulus,lower_alignment l k ⟨q,q9⟩ hq,eq]
  split <;> rfl

theorem owner_modulus (table : PathData.Table s) (hq : q ≤ OwnerPath.top (owner k)) :
    (s.getHalfword (OwnerPath.tab (owner k) q)).zeroExtend 64 =
      word (Wire.pathMod k (slot (ownerStart k + q))) := by
  have h6 : q < 6 := by have := OwnerPath.bound (owner k); omega
  rw [table.owner _ q hq, owner_alignment k ⟨q,h6⟩ hq]

end Alias29.U2752.Signer.Scan.PathWire
