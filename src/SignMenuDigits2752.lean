import Alias29FieldStore
import SignLookupTable
import SignMenuRun2752
import SignStoreDecode
import SignHistoryRetry

/-! The two owner-menu degrees come from the low nibbles of the first
halfword selected by the field decoder. The cap bytes used to schedule
the ordinary rows are separate. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1100000

variable {s t : MachineState} {g : Cached.Args}

/-- The actual two byte loads made at the chain launch sites. -/
def Degrees (s : MachineState) := ∀ j < 2, MenuMiss.degree s j ≤ 7

theorem Degrees.keep (d : Degrees s) (mem : t.getMem 5120 = s.getMem 5120) : Degrees t := by
  intro j hj
  rw [MenuMiss.degree,mem]
  exact d j hj

/-- The two token words below the payload can change during startup. -/
def High (s t : MachineState) := ∀ x : Word, 0xff6000 ≤ x.toNat → t.getMem x = s.getMem x

theorem High.trans {u : MachineState} (f : High s t) (g : High t u) : High s u :=
  fun x hx => (g x hx).trans (f x hx)

theorem High.of_keeps (k : Keeps s t) : High s t := fun x hx => k x (.inr (.inr hx))

theorem High.of_retry (f : ∀ x, RetryWord x → t.getMem x = s.getMem x) : High s t :=
  fun x hx => f x (.inr hx)

theorem Table.high (tab : Table s) (keep : High s t) : Table t := by
  have rd (j : Nat) (hj : j < 1233) :
      t.getByte (MenuMiss.w (0xffb400+j)) = s.getByte (MenuMiss.w (0xffb400+j)) := by
    rw [MachineState.getByte,keep]
    · rfl
    rw [alignToDword_toNat,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
    omega
  constructor
  · intro j hj; rw [rd j hj]; exact tab.1 j hj
  · intro j hj; rw [rd j (by omega)]; exact tab.2 j hj

def Top (s : MachineState) := Fields.Reads s Alphabet.top 255 0xffc000

private theorem skip (n : Nat) (xs : List Nat) :
    (xs.flatMap dataBlock).drop (n*256) = (xs.drop n).flatMap dataBlock := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have len : (dataBlock x).length = 256 := List.length_ofFn
      have first : ((dataBlock x) ++ xs.flatMap dataBlock).drop 256 = xs.flatMap dataBlock := by
        rw [← len,List.drop_left]
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,first,ih,List.drop_succ_cons]

private theorem topWindow :
    (image.data.drop (96*256)).take 510 = Images.unpack 8 510 Alphabet.top := by
  refine (congrArg (List.take 510) (skip 96 _)).trans ?_
  decide +kernel

theorem Top.initial (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Top (initialState legacy2752 .sign input) := by
  have h := initial_data input
  rw [← List.take_append_drop (96*256) image.data] at h
  have p := h.right
  rw [List.length_take,data_length,← List.take_append_drop 510 (image.data.drop (96*256)),
    topWindow] at p
  exact Images.packedHalf (n:=255) p.left (by decide) (by decide)

theorem Top.keep (h : Top s) (f : High s t) : Top t := by
  intro i hi
  refine Eq.trans ?_ (h i hi)
  unfold MachineState.getHalfword
  rw [f]
  rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem selected (base : Word) (s : MachineState) (h : Top s) :
    Fields.loaded (Fields.st0 base s) Alphabet.top ((Fields.front s).toNat % 255) := by
  have read := (Fields.mem0 base s).reads h (by decide) (by decide)
  have hx : (Fields.post base 0 Fields.b0.res s).getReg .x7 =
      (rv64_remu (Fields.front s) 255#64 <<< (1 : Nat)) + 16760832#64 := rfl
  exact Fields.loadedAt (d:=0) 16760832#64 255#64 (Fields.front s) hx (by decide) read

/-! The first two stores share a destination word. The other ten
stores use offsets above 1024 relative to the port at 4096. -/

private theorem suffix_word (base : Word) (s : MachineState) :
    (Fields.suffix0 base s).getMem 5120 =
      let u := Fields.st0 base s
      Fields.merge4 (Fields.merge4 (u.getMem 5120) (u.getReg .x7) 0 false)
        ((Fields.st1 base u).getReg .x7) 4 false := by
  rfl

private theorem low (old x y : Word) :
    let z := Fields.merge4 (Fields.merge4 old x 0 false) y 4 false
    extractByte z 0 = Fields.nib x ∧ extractByte z 1 = Fields.nib (x >>> (4:Nat)) := by
  dsimp only
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    rw [extractByte_getLsbD] <;> interval_cases i <;>
    simp [Fields.merge4,replaceByte]

private theorem pair : ∀ i : Fin 255,
    let x := (BitVec.ofNat 16 (Alphabet.word Alphabet.top i.val)).zeroExtend 64
    (Fields.nib x).toNat ≤ 7 ∧ (Fields.nib (x >>> (4:Nat))).toNat ≤ 7 := by
  decide +kernel

theorem Top.decode (h : Top s) (base : Word) : Degrees (Fields.suffix0 base s) := by
  have loaded := selected base s h
  unfold Fields.loaded at loaded
  have n := pair ⟨(Fields.front s).toNat % 255,Nat.mod_lt _ (by decide)⟩
  intro j hj
  rw [MenuMiss.degree,suffix_word]
  dsimp only
  obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
  · rw [(low _ _ _).1,loaded]
    exact n.1
  · rw [(low _ _ _).2,loaded]
    exact n.2

private theorem profile_keeps (d : Degrees s) (b : s.getReg .x2 = 0x18d0) :
    Degrees (profile.res.toState s) := by
  apply d.keep
  apply Result.toState_getMem_frame
  simp only [profile.res,List.mem_cons,List.not_mem_nil,or_false]
  rintro x (rfl|rfl) <;> simp only [Addr.eval,E.eval,b] <;> decide

theorem Top.attached (h : Top s) (hp : s.pc = 0x13c0) (b : s.getReg .x2 = 0x18d0)
    (run : Steps image s 310 424 t) : Degrees t := by
  rw [attached_eq hp b run]
  let u := pay.res.toState (save.res.toState s)
  have f : Keeps s u := (save_run hp b).2.trans (pay_run (s:=save.res.toState s) rfl b).2
  have ok : Fields.Here image 0x16dc := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have ret := (Fields.part0 ok u rfl).2
  refine profile_keeps ((h.keep (.of_keeps f)).decode 0x16dc) ?_
  have x : (Fields.suffix0 0x16dc u).getReg .x2 = u.getReg .x2 :=
    congrArg (fun p => p.2.1) ret.2
  exact x.trans b

theorem Degrees.from_loaded (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (keep : High (initialState legacy2752 .sign input) s)
    (hp : s.pc = 0x13c0) (b : s.getReg .x2 = 0x18d0)
    (run : Steps image s 310 424 t) : Degrees t :=
  ((Top.initial input).keep keep).attached hp b run

#print axioms Top.initial
#print axioms Top.decode
#print axioms Degrees.from_loaded
end Alias29.U2752.Signer.Scan.Stores.Menu
