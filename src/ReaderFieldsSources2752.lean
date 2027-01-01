import SignLogOwnerOpening2752
import SignRingOpeningInputs
import SignWinningMarks

/-! R9aFields2752: collect the pre-callback reads, with no returned path. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.OwnerFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerCodec (tip bytes)
open Reveal.Opening (record Row half quarter)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

structure Reads where
  salt : ℕ
  saved : ℕ → ℕ
  left : ℕ
  right : ℕ
  bank : Fin 21 → ℕ
  nonce : Fin 4 → ℕ
  ring : ℕ
  root : ℕ
  leaf : Fin 4 → ℕ

def Reads.array (v : Reads) (n : ℕ) : ℕ :=
  if n = 0 then v.salt
  else if n = 2 then v.left
  else if n = 3 then v.right
  else if h : 48 ≤ n ∧ n < 69 then v.bank ⟨n-48,by omega⟩
  else if h : 134 ≤ n ∧ n < 138 then v.nonce ⟨n-134,by omega⟩
  else if n = 138 then v.ring
  else if n = 139 then v.root
  else if h : 140 ≤ n ∧ n < 144 then v.leaf ⟨n-140,by omega⟩
  else v.saved n

def collect (u s : MachineState) (a : BitVec 256) (salt : ℕ)
    (nonce : Fin 4 → ℕ) (root : ℕ) (leaf : Fin 4 → ℕ) : Reads :=
  ⟨salt,fun n => (PackValue.triple s.mem n).toNat,
    (bytes (record u (Row.half.sibling u (u.getReg .x17)))).toNat,
    (bytes (record u (Row.quarter.sibling u (half u)))).toNat,
    fun j => (bytes (Reveal.lowerValue u (winningMark a j))).toNat,
    nonce,(u.getWord32 (quarter u + 48)).toNat,root,leaf⟩

theorem collect_eq {r : ℕ} {ps : Lower.Pairs} {s : MachineState} {a : BitVec 256}
    {salt root : ℕ} {nonce leaf : Fin 4 → ℕ}
    (ok : Ranges (input r ps s a))
    (hs : ok.head.salt.val = salt)
    (hn : ∀ j, (ok.head.leafNonce j).val = nonce j)
    (ht : ok.head.top.val = root)
    (hl : ∀ j, (ok.head.leaf j).val = leaf j) :
    ∀ n, n < 144 →
      (collect (tip r ps s) s a salt nonce root leaf).array n = input r ps s a n := by
  intro n _
  unfold Reads.array
  split
  · subst n; exact hs.symm
  split
  · subst n; rfl
  split
  · subst n; rfl
  split
  · next h =>
      let j : Fin 21 := ⟨n-48,by omega⟩
      have e := input_winning (r := r) (ps := ps) (t := s) (ans := a) j
      rw [show 48+j.val = n by dsimp [j]; omega] at e
      exact e.symm
  split
  · next h =>
      let j : Fin 4 := ⟨n-134,by omega⟩
      have e : input r ps s a (134+j.val) = nonce j := hn j
      rw [show 134+j.val = n by dsimp [j]; omega] at e
      exact e.symm
  split
  · subst n
    exact (input_nonce (ans := a) ok.nonce_zero.2 ok.nonce_zero.1).symm
  split
  · subst n; exact ht.symm
  split
  · next h =>
      let j : Fin 4 := ⟨n-140,by omega⟩
      have e : input r ps s a (140+j.val) = leaf j := hl j
      rw [show 140+j.val = n by dsimp [j]; omega] at e
      exact e.symm
  · unfold input
    rw [expected,dif_neg (by omega),OwnerCodec.replacement,if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl

#print axioms collect_eq
end Alias29.U2752.Signer.Scan.OwnerFinish
end
