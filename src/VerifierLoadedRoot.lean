import VerifierLoadedFuel
import VerifierOwnerMerge
import VerifierOwnerEntry2752
import VerifierRootWords2752

/-! From the loaded verifier to the first owner path record. The
digest and unpacked fields supply all loop preconditions. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted good)
open Descriptors (profileIndex)
open PathBudget (repeats start)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1400000

variable {z s : MachineState} {input : ShrincsGolf.Input size .verify} {h : Hash}
  {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}

theorem loaded {k : Fin 4} {sig : Wire.Sig2752 k} (r : Unpack.Records s sig) :
    Parent.Loaded s sig := by
  intro i
  have := (Sibling.sizes k i).2
  refine ⟨(r.path i).1, ?_⟩
  rw [(r.path i).2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def direction (a : Accepted) := BitVec.ofNat 64 (OwnerRoot.site a).val

theorem ready (r : RootWords.AtPath z s input a w h) :
    Parent.Ready s w (start (profileIndex a) 0) (repeats (profileIndex a) 0) ∧
    NodeAt s (start (profileIndex a) 0) (direction a) (OwnerRoot.location a).val
      (PathMerge.parent (RootWords.answer a w h)) := by
  refine ⟨⟨.inl r.pc, loaded r.records, r.ptr, PathBudget.room _ _, ?_⟩,
    ⟨r.amount, r.index, ?_, r.kind, ?_, ?_⟩⟩
  · rw [r.level, r.limit, show (0 : Word).toNat = 0 by rfl, Nat.zero_add,
      (length _).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 3 + Locate.profileOf a % 2 +
        Locate.profileOf a / 2 < 2^64 by
          have b : Locate.profileOf a < 4 := (profileIndex a).isLt
          omega)]
    rfl
  · rw [direction, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact (OwnerRoot.site a).isLt
  · rw [r.tree, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [r.level]
    rfl

/-- The 545 calls up to the ordered labels and the single opening
are evaluated under one fixed function. The run retains the exact
instruction and ordinary-cycle counts for arbitrary remaining fuel. -/
theorem to_root (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input,g⟩
    let z := initialState (submission kg sg image) .verify input
    ∀ w : Wire.Sig2752 (profileIndex a), Wire.unpack _ input.2.2 = some w →
      ∃ s i c, RootWords.AtPath z s input a w h ∧ i ≤ 78577 ∧ c ≤ 114532 ∧
        Unary.Run h z s i c 546 := by
  intro a z w parsed
  obtain ⟨y,i,j,out,hi,hj,run⟩ := RingCost.from_loader kg sg input h g w parsed
  obtain ⟨s,root,_,_,openRun⟩ := RootWords.execute out
  obtain ⟨_,front⟩ := of_exact run
  obtain ⟨_,last⟩ := of_exact openRun
  exact ⟨s,_,_,root,by omega,by omega,front.trans last⟩

end Alias29.U2752.Verifier.LoadedPath
