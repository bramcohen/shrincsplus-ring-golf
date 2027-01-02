import SignOwnerClosed
import SignOwnerHead

/-! Read the typed non-path fields before the selected offer. The 21
HT0 marks use the winning answer, independent of stale digit memory. -/
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.OwnerOffer.Callback (Done drawn decoded)
open OwnerCodec (tip Head replacement)
open Lower (Pairs)
open OwnerPath (Height)
open Reveal.Opening (Row Node half quarter)
open Reveal (atN atN_nat lowerValue)
open PackValue (addr triple)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- All three records with payloads used by the opening lie in the
owner menu below the temporary register save area. -/
structure Menu (s : MachineState) : Prop where
  halfSibling : (Row.half.sibling s (s.getReg .x17)).toNat + 56 ≤ 0x100000
  quarterSibling : (Row.quarter.sibling s (half s)).toNat + 56 ≤ 0x100000
  selected : (quarter s).toNat + 56 ≤ 0x100000

def winningMark (a : BitVec 256) (j : Fin 21) :=
  atN (0x800000 + 24*(54*j.val + (53 - decoded a j)))

def expected (u : MachineState) (a : BitVec 256) (i : Nat) : Option (BitVec 192) :=
  if hi : 48 ≤ i ∧ i < 69 then
    some (OwnerCodec.bytes (lowerValue u (winningMark a ⟨i-48,by omega⟩)))
  else replacement u i

def Winning (x : Head) (r : Nat) (p : Pairs) (s : MachineState) (a : BitVec 256) :=
  ∀ i (hi : i < 144), ((expected (tip r p s) a i).getD (triple s.mem i)).toNat =
    x.values[i]'(by rw [Head.size]; exact hi)

variable {s t : MachineState} {l : Height} {r : Nat} {p : Pairs} {a : BitVec 256}

private theorem mark (done : Done (tree l) s t a) (yes : drawn s a) (j : Fin 21) :
    lowerValue (tip r p t) (Reveal.Zero.mark (tip r p t) j.val) =
      lowerValue (tip r p s) (winningMark a j) := by
  let u := tip r p s
  let v := tip r p t
  have dg : (Reveal.digit v j.val).toNat = decoded a j := by
    rw [Reveal.digit,Nat.mul_comm 8]
    exact done.output yes j
  have same : Reveal.Zero.mark v j.val = winningMark a j := by
    rw [Reveal.Zero.mark,dg]
    rfl
  have keep (k : Word) (lim : k.toNat ≤ 16) :
      v.getMem (winningMark a j+k) = u.getMem (winningMark a j+k) := by
    have high : 0x100070 ≤ (winningMark a j+k).toNat := by
      rw [winningMark,BitVec.toNat_add,atN_nat (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    exact kept done _ (by omega) (.inr high)
  have low : v.getMem (winningMark a j) = u.getMem (winningMark a j) := by
    simpa only [show winningMark a j + 0 = winningMark a j from BitVec.add_zero _]
      using keep 0 (by decide)
  change lowerValue v (Reveal.Zero.mark v j.val) = lowerValue u (winningMark a j)
  rw [same,lowerValue,low,keep 8 (by decide),keep 16 (by decide)]
  rfl

theorem changed (done : Done (tree l) s t a) (yes : drawn s a)
    (valid : Records (tip r p s)) (sep : Menu (tip r p s)) (i : Nat) :
    replacement (tip r p t) i = expected (tip r p s) a i := by
  by_cases marks : 48 ≤ i ∧ i < 69
  · rw [expected,dif_pos marks,replacement,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos marks,mark (r:=r) (p:=p) done yes ⟨i-48,by omega⟩]
  let u := tip r p s
  let v := tip r p t
  have links : Links u v := (linked done yes valid).2
  have same (x : Word) (lo : 0x420a8 ≤ x.toNat) (outside : Stores.OwnerOffer.Outside x) :
      v.getMem x = u.getMem x := kept done x lo outside
  have recEq (z : Word) (hz : Node z) (endAt : z.toNat + 56 ≤ 0x100000) :
      Reveal.Opening.record v z = Reveal.Opening.record u z := by
    have keep (k : Word) (lim : k.toNat ≤ 40) : v.getMem (z+k) = u.getMem (z+k) := by
      have lo := hz.min
      have pos : (z+k).toNat = z.toNat + k.toNat := by
        rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
      exact same _ (by omega) (.inl (by omega))
    rw [Reveal.Opening.record,keep 24 (by decide),keep 32 (by decide),keep 40 (by decide)]
    rfl
  have nc : v.getWord32 (quarter u+48) = u.getWord32 (quarter u+48) := by
    have lo := (valid.selectedQuarter.link .quarter false).2
    change 0x80000 ≤ (alignToDword (quarter u + 0 + 48)).toNat at lo
    rw [show quarter u + 0 = quarter u from BitVec.add_zero _] at lo
    have hi : (alignToDword (quarter u + 48)).toNat < 0x100010 := by
      have endAt : (quarter u).toNat + 56 ≤ 0x100000 := sep.selected
      rw [alignToDword_toNat,BitVec.toNat_add,show (48:Word).toNat = 48 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    unfold MachineState.getWord32
    rw [same _ (by omega) (.inl hi)]
  change replacement v i = expected u a i
  rw [expected,dif_neg marks,replacement,replacement,links.siblingH,links.siblingQ,
    links.selected,recEq _ valid.adjacentHalf sep.halfSibling,
    recEq _ valid.adjacentQuarter sep.quarterSibling,nc,
    same 0x70d00 (by decide) (.inl (by decide)),same 0x70cf8 (by decide) (.inl (by decide)),
    if_neg marks,if_neg marks]

theorem unchanged (done : Done (tree l) s t a) {i : Nat} (hi : i < 144) :
    triple t.mem i = triple s.mem i := by
  have keep (k : Word) (lim : k.toNat ≤ 16) : t.mem (addr i+k) = s.mem (addr i+k) := by
    have pos : (addr i+k).toNat = 0x70000+24*i+k.toNat := by
      have base : (addr i).toNat = 0x70000 + 24*i := atN_nat (by omega)
      rw [BitVec.toNat_add,base,Nat.mod_eq_of_lt (by omega)]
    exact kept done _ (by omega) (.inl (by omega))
  have low := keep 0 (by decide)
  rw [show addr i + 0 = addr i from BitVec.add_zero _] at low
  rw [triple,low,keep 8 (by decide),keep 16 (by decide)]
  rfl

theorem head_agrees (done : Done (tree l) s t a) (yes : drawn s a)
    (valid : Records (tip r p s)) (sep : Menu (tip r p s)) {head : Head}
    (common : Winning head r p s a) : head.agrees r p t := by
  intro i hi
  rw [changed done yes valid sep,unchanged done hi]
  exact common i hi

end Alias29.U2752.Signer.Scan.OwnerFinish
