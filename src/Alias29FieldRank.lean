import Alias29FieldCollect
import Alias29CheckFull
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot Digest
set_option maxHeartbeats 60000
set_option maxRecDepth 3000

def payloadRank (x : Accepted) : Ranks := (layout x).2.2.2.1
def limbsV (x : Accepted) := (limbs x.val).2.1.val
def limbsW (x : Accepted) := (limbs x.val).2.2.1.val
def limbsZ (x : Accepted) := (limbs x.val).2.2.2.val

def packed (x : Accepted) : RankParts := (permute (fields (accepted x))).2.2.2.2.1
theorem parts (x : Accepted) : ranks (payloadRank x) = packed x := ranks.apply_symm_apply _
theorem top3 (x : Accepted) :
    (payloadRank x).val%255 = limbsV x/5265%255 ∧
    (payloadRank x).val/255%255 = limbsV x/5265/255%255 ∧
    (payloadRank x).val/255/255/p/p = limbsV x/5265/255/255%255 := by
  have eq (v : Nat) :
      v%base/39/135%255 = v/5265%255 ∧ v%base/39/135/255%255 = v/5265/255%255 ∧
      v%base/39/135/255/255 = v/5265/255/255%255 := by unfold base; omega
  have h := parts x
  exact ⟨(congrArg (fun a => a.1.val) h).trans (eq (limbsV x)).1,
    (congrArg (fun a => a.2.1.val) h).trans (eq (limbsV x)).2.1,
    (congrArg (fun a => a.2.2.2.2.val) h).trans (eq (limbsV x)).2.2⟩

def two (x : Accepted) := limbsW x%p + limbsZ x%p*p
theorem joined (x : Accepted) :
    (payloadRank x).val/255/255%(p*p) = two x := by
  have h := parts x
  have l : (payloadRank x).val/255/255%p = limbsW x%p := congrArg (fun a => a.2.2.1.val) h
  have r : (payloadRank x).val/255/255/p%p = limbsZ x%p := congrArg (fun a => a.2.2.2.1.val) h
  rw [Nat.mod_mul,l,r,Nat.mul_comm p];rfl

theorem cutMod (x d m : Nat) (h : d*m ∣ p*p) :
    x/d%m = x%(p*p)/d%m := (Digest.slice x d m (p*p) h).symm
theorem cut3 (y : Nat) : y%1445 = y%(p*p)%1445 := by
  exact (Nat.mod_mod_of_dvd y (by decide : 1445 ∣ p*p)).symm
theorem cut4 (y : Nat) : y/1445%1445 = y%(p*p)/1445%1445 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445) 1445 (by decide)
theorem cut5 (y : Nat) : y/1445/1445%1445 = y%(p*p)/1445/1445%1445 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445) 1445 (by decide)
theorem cut6 (y : Nat) : y/1445/1445/1445%1445 = y%(p*p)/1445/1445/1445%1445 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445) 1445 (by decide)
theorem cut7 (y : Nat) : y/1445/1445/1445/1445%1445 = y%(p*p)/1445/1445/1445/1445%1445 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445*1445) 1445 (by decide)
theorem cut8 (y : Nat) : y/1445/1445/1445/1445/1445%1445 = y%(p*p)/1445/1445/1445/1445/1445%1445 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445*1445*1445) 1445 (by decide)
theorem cut9 (y : Nat) : y/1445/1445/1445/1445/1445/1445%2025 = y%(p*p)/1445/1445/1445/1445/1445/1445%2025 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445*1445*1445*1445) 2025 (by decide)
theorem cut10 (y : Nat) : y/1445/1445/1445/1445/1445/1445/2025%2025 = y%(p*p)/1445/1445/1445/1445/1445/1445/2025%2025 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445*1445*1445*1445*2025) 2025 (by decide)
theorem cut11 (y : Nat) : y/1445/1445/1445/1445/1445/1445/2025/2025%2025 = y%(p*p)/1445/1445/1445/1445/1445/1445/2025/2025%2025 := by
  try simp only [Nat.div_div_eq_div_mul]
  exact cutMod y (1445*1445*1445*1445*1445*1445*2025*2025) 2025 (by decide)
def serialize (m : Mem) (u : Alphabet.Symbols) : Mem :=
  let m := write m 0 Alphabet.top u.1.val
  let m := write m 1 Alphabet.second u.2.1.val
  let m := write m 11 Alphabet.guard u.2.2.2.2.2.2.2.2.2.2.2.val
  let m := write m 2 Alphabet.middle u.2.2.1.val
  let m := write m 3 Alphabet.middle u.2.2.2.1.val
  let m := write m 4 Alphabet.middle u.2.2.2.2.1.val
  let m := write m 5 Alphabet.middle u.2.2.2.2.2.1.val
  let m := write m 6 Alphabet.middle u.2.2.2.2.2.2.1.val
  let m := write m 7 Alphabet.middle u.2.2.2.2.2.2.2.1.val
  let m := write m 8 Alphabet.last u.2.2.2.2.2.2.2.2.1.val
  let m := write m 9 Alphabet.last u.2.2.2.2.2.2.2.2.2.1.val
  let m := write m 10 Alphabet.last u.2.2.2.2.2.2.2.2.2.2.1.val
  m

theorem serializeEq (m : Mem) (x : Accepted) :
    serialize m (Alphabet.decode (payloadRank x)) = seq1 m (limbsV x/5265) (two x) := by
  obtain ⟨h0,h1,h11⟩ := top3 x
  have hg : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.2.2.2.2.2.val = limbsV x/5265/255/255%255 := by
    have e (y : Nat) : y/1445/1445/1445/1445/1445/1445/2025/2025/2025 = y/p/p := by
      simp only [Nat.div_div_eq_div_mul]; rfl
    exact (e ((payloadRank x).val/255/255)).trans h11
  have h2 : (Alphabet.decode (payloadRank x)).2.2.1.val = two x%1445 := by
    rw [←joined]
    exact cut3 ((payloadRank x).val/255/255)
  have h3 : (Alphabet.decode (payloadRank x)).2.2.2.1.val = two x/1445%1445 := by
    rw [←joined]
    exact cut4 ((payloadRank x).val/255/255)
  have h4 : (Alphabet.decode (payloadRank x)).2.2.2.2.1.val = two x/1445/1445%1445 := by
    rw [←joined]
    exact cut5 ((payloadRank x).val/255/255)
  have h5 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.1.val = two x/1445/1445/1445%1445 := by
    rw [←joined]
    exact cut6 ((payloadRank x).val/255/255)
  have h6 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.1.val = two x/1445/1445/1445/1445%1445 := by
    rw [←joined]
    exact cut7 ((payloadRank x).val/255/255)
  have h7 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.2.1.val = two x/1445/1445/1445/1445/1445%1445 := by
    rw [←joined]
    exact cut8 ((payloadRank x).val/255/255)
  have h8 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.2.2.1.val = two x/1445/1445/1445/1445/1445/1445%2025 := by
    rw [←joined]
    exact cut9 ((payloadRank x).val/255/255)
  have h9 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.2.2.2.1.val = two x/1445/1445/1445/1445/1445/1445/2025%2025 := by
    rw [←joined]
    exact cut10 ((payloadRank x).val/255/255)
  have h10 : (Alphabet.decode (payloadRank x)).2.2.2.2.2.2.2.2.2.2.1.val = two x/1445/1445/1445/1445/1445/1445/2025/2025%2025 := by
    rw [←joined]
    exact cut11 ((payloadRank x).val/255/255)
  have ha : (Alphabet.decode (payloadRank x)).1.val = limbsV x/5265%255 := h0
  have hb : (Alphabet.decode (payloadRank x)).2.1.val = limbsV x/5265/255%255 := h1
  simp only [serialize,ha,hb,hg,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  rfl
#print axioms serializeEq
end Alias29.Images.Fields
