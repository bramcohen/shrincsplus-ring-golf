import SignOwnerPathInputs
import SignOwnerSources

/-! The concrete inputs of all 180 wire fields determine the signed
bytes before the selected owner callback changes any memory. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base (readBuffer_getByte_eq)
open Uniform2752.Digest (Place)
open Stores.OwnerOffer (query)
open Stores.OwnerOffer.Callback (status Veto)
open OwnerCodec (tip)
open PathWire (profile owner ownerRow observed Linked Header MenuLinks ZeroPads)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {s d old v : MachineState} {p : Place} {a : BitVec 256} {hash : Hash}
  {f : Records p a old d s} {sig : Wire.Sig2752 (profile p)} {c : Nat}
local notation "picked" => ownerRow a (profile p)
local notation "pairs" => observed (profile p) picked s

/-- Fields 0 through 143 are read from pre-offer memory using the
winning reply. The remaining fields use the five traversal inputs. -/
def emittedFields (f : Records p a old d s) (h : Hash) : List Nat :=
  List.ofFn (fun i : Fin 144 => OwnerFinish.input picked pairs s (h (query s)) i.val) ++
  List.ofFn (fun i : Fin 36 =>
    Verifier.pathQuotient (Wire.pathMod (profile p) i) (f.siblingValue i))

theorem emitted_length (f : Records p a old d s) (h : Hash) :
    (f.emittedFields h).length = 180 := by
  simp [emittedFields]

/-- The numeric output as obtained by applying the reference layout
to the actual list of inputs. -/
def emittedNumber (f : Records p a old d s) (h : Hash) : Nat :=
  let strips := Wire.Split.refPack (Wire.layout (profile p)) (f.emittedFields h)
  strips.1 + 256^2549 * strips.2

def allowance (p : Place) := 676*OwnerPath.height (owner (profile p))+93283

theorem allowance_le (p : Place) : allowance p ≤ 97339 := by
  unfold allowance
  generalize owner (profile p) = l
  cases l <;> decide

structure Emitted (f : Records p a old d s) (h : Hash) (sig : Wire.Sig2752 (profile p))
    (v : MachineState) (c : Nat) : Prop where
  fields : Wire.fields sig = f.emittedFields h
  sources : f.Sources picked pairs sig.path
  cycles : c ≤ allowance p
  data : readBuffer v 80 2752 = Wire.pack sig
  decoded : Wire.unpack (profile p) (readBuffer v 80 2752) = some sig
  run : ∀ fuel, allowance p ≤ fuel →
    evalWithAnswerFn h (Riscv.execute image fuel s) = ⟨.success,v,c,1⟩

theorem Emitted.number (out : f.Emitted hash sig v c) :
    (readBuffer v 80 2752).toNat = f.emittedNumber hash := by
  rw [out.data,(Wire.pack_toNat sig).1,out.fields]
  rfl

theorem Emitted.byte (out : f.Emitted hash sig v c) (j : Nat) (hj : j < 2752) :
    (v.getByte (BitVec.ofNat 64 (80+j))).toNat =
      f.emittedNumber hash / 2^(8*j) % 256 := by
  rw [readBuffer_getByte_eq v 80 2752 j hj,BitVec.extractLsb'_toNat,out.number,
    Nat.shiftRight_eq_div_pow]

theorem Emitted.uniform (out : f.Emitted hash sig v c) :
    c ≤ 97339 ∧ ∀ fuel,
      evalWithAnswerFn hash (Riscv.execute image (fuel+97339) s) = ⟨.success,v,c,1⟩ :=
  ⟨out.cycles.trans (allowance_le p),
    fun fuel => out.run (fuel+97339) ((allowance_le p).trans (Nat.le_add_left _ _))⟩

/-- The memory and reply determine both the head and the path of
the output signature. -/
theorem emit (f : Records p a old d s) (header : Header s)
    (offer : OwnerFinish.Offer (owner (profile p)) s)
    (links : Linked (profile p) picked s) (menu : MenuLinks (tip picked pairs s))
    (small : f.Bounded) (z : ZeroPads old)
    (hit : status s (hash (query s)) = 1) (good : ¬ Veto s)
    (ok : OwnerFinish.Ranges (OwnerFinish.input picked pairs s (hash (query s)))) :
    ∃ v c, f.Emitted hash (ok.head.attach (f.pathFields small)) v c := by
  obtain ⟨path,v,c,src,cap,data,decode,run⟩ :=
    f.selected header offer links menu (f.bounded_iff.mp small) z hit good ok.winning
  have eq := path_eq small src
  rw [eq] at src data decode
  refine ⟨v,c,ok.fields (f.pathFields small),src,cap,data,decode,?_⟩
  intro fuel enough
  rw [← Nat.sub_add_cancel enough]
  exact run _

/-- The field bounds can all be checked in the pre-offer state,
independently of which HT0 bank marks the answer selects. -/
theorem emit_from_memory (f : Records p a old d s) (header : Header s)
    (offer : OwnerFinish.Offer (owner (profile p)) s)
    (links : Linked (profile p) picked s) (menu : MenuLinks (tip picked pairs s))
    (small : f.Bounded) (z : ZeroPads old)
    (hit : status s (hash (query s)) = 1) (good : ¬ Veto s)
    (ok : OwnerFinish.SourceBounds (profile p) (tip picked pairs s)) :
    ∃ v c, f.Emitted hash
      ((ok.ranges (hash (query s))).head.attach (f.pathFields small)) v c :=
  f.emit header offer links menu small z hit good (ok.ranges _)

end Alias29.U2752.Signer.Scan.Attached.Route.Records
