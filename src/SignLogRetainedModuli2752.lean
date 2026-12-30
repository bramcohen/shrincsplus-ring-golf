import SignLogRetainedSelected2752

/-! See SignLogRetainedModuli2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}
open Attached (lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
variable {p : Place} {pairs : Lower.Pairs}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (lowerGroup lowerLayout)
open PathWire (profile)
open Verifier.PathBudget (width start)

def edgeLo (l : Layer) (k : Fin 4) :=
  Lower.byLayer (lower l) 512 (if k.val % 2 = 0 then 1024 else 992) 512

def edgeHi (l : Layer) (k : Fin 4) :=
  Lower.byLayer (lower l) 1023 (if k.val % 2 = 0 then 1983 else 1023) 1023

def thresholds : Layer → List ℕ
  | .ht1 => [2,4,8,16,32,64,128,248,256,496,992,1984]
  | _ => [2,4,8,16,32,64,128,256,512,1024]

def band (l : Layer) (a b : ℕ) :=
  (thresholds l).all (fun c => decide (a < c) == decide (b < c))

theorem band_eq {l : Layer} {a b n : ℕ} (safe : band l a b = true)
    (lo : a ≤ n) (hi : n ≤ b) : LogHeap.modulus l n = LogHeap.modulus l a := by
  have eq (c : ℕ) (hc : c ∈ thresholds l) : (n < c) = (a < c) := by
    have cmp := List.all_eq_true.mp safe c hc
    by_cases ha : a < c
    · have hb : b < c := by
        by_contra no
        simp [ha,no] at cmp
      exact propext (by omega)
    · exact propext (by omega)
  cases l with
  | ht0 | ht2 =>
    simp only [LogHeap.modulus,LogHeap.schedule,eq 2 (by decide),
      eq 4 (by decide),
      eq 8 (by decide),
      eq 16 (by decide),
      eq 32 (by decide),
      eq 64 (by decide),
      eq 128 (by decide),
      eq 256 (by decide),
      eq 512 (by decide),
      eq 1024 (by decide)]
  | ht1 =>
    simp only [LogHeap.modulus,LogHeap.schedule,eq 2 (by decide),
      eq 4 (by decide),
      eq 8 (by decide),
      eq 16 (by decide),
      eq 32 (by decide),
      eq 64 (by decide),
      eq 128 (by decide),
      eq 248 (by decide),
      eq 256 (by decide),
      eq 496 (by decide),
      eq 992 (by decide),
      eq 1984 (by decide)]

theorem edgeRange (p : Place) (l : Layer) :
    edgeLo l (profile p) ≤ 2^(depth p l+1) + Lower.route (lower l) (row p l) ∧
    2^(depth p l+1) + Lower.route (lower l) (row p l) ≤ edgeHi l (profile p) := by
  have a : p.1.val < 512 := p.1.isLt
  have b : p.2.1.val < 992 := p.2.1.isLt
  have c : p.2.2.1.val < 512 := p.2.2.1.isLt
  cases l <;> simp only [edgeLo,edgeHi,profile,Stores.profileNumber,depth,row,lower,
    Lower.depth,Lower.route,Lower.byLayer] <;> (try split_ifs) <;> omega

def wireSlot (l : Layer) (k : Fin 4) (m : ℕ) : Fin 36 :=
  ⟨((start k (lowerGroup (lower l))).val + m) % 36,Nat.mod_lt _ (by decide)⟩

-- SignLogEdgeBands2752.md
private theorem plainSafe : ∀ m : Fin 9,
    band .ht0 (512 / 2^(m.val+2)) (1023 / 2^(m.val+2)) = true := by decide +kernel

private theorem evenSafe : ∀ m : Fin 9,
    band .ht1 (1024 / 2^(m.val+2)) (1983 / 2^(m.val+2)) = true := by decide +kernel

private theorem oddSafe : ∀ m : Fin 9,
    band .ht1 (992 / 2^(m.val+2)) (1023 / 2^(m.val+2)) = true := by decide +kernel

theorem edgeSafe (l : Layer) (k : Fin 4) (m : Fin 9) :
    band l (edgeLo l k / 2^(m.val+2)) (edgeHi l k / 2^(m.val+2)) = true := by
  cases l with
  | ht0 | ht2 => exact plainSafe m
  | ht1 =>
    unfold edgeLo edgeHi
    by_cases e : k.val % 2 = 0
    · rw [if_pos e,if_pos e]
      exact evenSafe m
    · rw [if_neg e,if_neg e]
      exact oddSafe m

private theorem edgeSlice (l : Layer) (k : Fin 4) :
    let s := (Verifier.PathBudget.start k (lowerGroup (lower l))).val
    let n := Verifier.PathBudget.width k (lowerGroup (lower l))
    s+n ≤ 36 ∧ ((Verifier.moduli k.val).drop s).take n =
      List.ofFn (fun j : Fin n => LogHeap.modulus l (edgeLo l k / 2^(j.val+2))) := by
  have cases4 : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases cases4 k with rfl|rfl|rfl|rfl <;> cases l <;> exact ⟨by decide,rfl⟩

#print axioms edgeSlice

private theorem edgeValue (l : Layer) : ∀ k : Fin 4, ∀ m : Fin 9,
    m.val < Verifier.PathBudget.width k (lowerGroup (lower l)) →
    LogHeap.modulus l (edgeLo l k / 2^(m.val+2)) = Wire.pathMod k (wireSlot l k m.val) := by
  intro k m hm
  obtain ⟨bound,eq⟩ := edgeSlice l k
  have ix := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hm _) bound
  have lookup := congrArg (fun xs : List Nat => xs[m.val]?) eq
  rw [List.getElem?_take_of_lt hm,List.getElem?_drop,List.getElem?_ofFn,dif_pos hm] at lookup
  unfold Wire.pathMod wireSlot
  rw [List.getD_eq_getElem?_getD]
  change _ = ((Verifier.moduli k.val)[((Verifier.PathBudget.start k (lowerGroup (lower l))).val + m.val)%36]?).getD 0
  rw [Nat.mod_eq_of_lt ix,lookup]
  rfl

#print axioms plainSafe
#print axioms evenSafe
#print axioms oddSafe
#print axioms edgeSafe
#print axioms edgeValue

theorem edgeCheck (l : Layer) : ∀ k : Fin 4, ∀ m : Fin 9,
    m.val < Verifier.PathBudget.width k (lowerGroup (lower l)) →
    band l (edgeLo l k / 2^(m.val+2)) (edgeHi l k / 2^(m.val+2)) = true ∧
    LogHeap.modulus l (edgeLo l k / 2^(m.val+2)) = Wire.pathMod k (wireSlot l k m.val) := by
  exact fun k m hm => ⟨edgeSafe l k m,edgeValue l k m hm⟩

theorem walkMod (p : Place) (l : Layer) {m : ℕ} {j : Fin 36}
    (hm : m < Verifier.PathBudget.width (profile p) (lowerGroup (lower l)))
    (pos : j.val = (start (profile p) (lowerGroup (lower l))).val + m) :
    LogHeap.modulus l (walk l (row p l) (m+2)) = Wire.pathMod (profile p) j := by
  have cap : ∀ k : Fin 4, Verifier.PathBudget.width k (lowerGroup (lower l)) ≤ 9 := by cases l <;> decide +kernel
  obtain ⟨safe,eq⟩ := edgeCheck l (profile p) ⟨m,lt_of_lt_of_le hm (cap _)⟩ hm
  have slot : wireSlot l (profile p) m = j := by
    apply Fin.ext
    rw [wireSlot]
    exact (congrArg (· % 36) pos.symm).trans (Nat.mod_eq_of_lt j.isLt)
  have range := edgeRange p l
  rw [← slot]
  exact (band_eq (n := walk l (row p l) (m+2)) safe (Nat.div_le_div_right range.1) (Nat.div_le_div_right range.2)).trans eq

#print axioms edgeLo
#print axioms edgeHi
#print axioms thresholds
#print axioms band
#print axioms wireSlot

#print axioms band_eq
#print axioms edgeRange
#print axioms edgeCheck
#print axioms walkMod
end Alias29.U2752.LogHeap.Logical.Traverse
end
