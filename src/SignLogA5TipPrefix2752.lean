import SignLogA5TipResult2752

/-! See SignLogA5TipAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open Alias29.U2752.Signer.OwnerMenu
open Cache (Slot Paired addrOf credit)
open Uniform2752.Digest (Place)
variable {q : Hash} {h : Owner.Height} {L M : Finset (Slot h)} {d : Place}
  {s' t' u' v' : MachineState}

structure Row (L : Finset (Slot h)) (s t : MachineState) (b : ℕ) : Prop where
  low : t.getMem (w b) = s.getMem (w b)
  high : t.getMem (w (b+8)) = s.getMem (w (b+8))
  label : read t (b+24) = read s (b+24)
  flag : read t (b+28) = read s (b+28)
  links : ∀ j < 2, ∃ x ∈ L, 20 ≤ x.2.val ∧
    s.getWord32 (w (b+4*j+16)) = (addrOf x).truncate 32 ∧
    t.getWord32 (w (b+4*j+16)) = (addrOf x).truncate 32

def Rows (L : Finset (Slot h)) (s t : MachineState) (a n : ℕ) :=
  ∀ j < n, Row L s t (a+32*j)

theorem sameSearch (rows : Rows L s t a n) (lo hi : Word) :
    search t.mem lo hi a n = search s.mem lo hi a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head : Row L s t a := by simpa using rows 0 (by omega)
    have low : t.mem (w a) = s.mem (w a) := head.low
    have high : t.mem (w (a+8)) = s.mem (w (a+8)) := head.high
    have tail : Rows L s t (a+32) n := by
      intro j hj
      rw [show a+32+32*j = a+32*(j+1) by omega]
      exact rows _ (by omega)
    rw [search,search]
    simp only [Same,probeCost,low,high,ih tail]

theorem samePlan {z : Hash} (rows : Rows L s t a n) (eq : reply z t v f a n = reply q s u f a n) :
    plan z t v f a n = plan q s u f a n := by
  unfold plan
  rw [eq]
  exact sameSearch rows _ _

theorem keep (e : Entry s p f a n) (back : Back q s u v p f a n)
    (done : Alias29.U2752.Signer.OwnerTip.Done v t p f a n) (L : Finset (Slot h)) : Cache.Keep L v t := by
  have := e.frame_lo
  have := e.apart
  have := e.room
  apply Cache.Keep.region
  intro z _ hi
  apply done.frame back.toReturned
  · rintro rfl; rw [small (by omega)] at hi; omega
  · rintro rfl; rw [small (by omega)] at hi; omega
  · intro i found eq
    obtain ⟨lo',hi',_⟩ := search_found found
    rw [eq,small (by omega)] at hi
    omega

structure Prior (s t : MachineState) (b : ℕ) (m : Option ℕ) : Prop where
  low : t.getMem (w b) = s.getMem (w b)
  high : t.getMem (w (b+8)) = s.getMem (w (b+8))
  label : read t (b+24) = read s (b+24)
  flag : read t (b+28) = if m = some b then 1 else read s (b+28)
  links : ∀ j < 2, t.getWord32 (w (b+4*j+16)) = s.getWord32 (w (b+4*j+16))

theorem prior (e : Entry s p f a n) (back : Back q s u v p f a n)
    (done : Alias29.U2752.Signer.OwnerTip.Done v t p f a n) (out : Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n)
    (k : ℕ) (hk : k < n) :
    Prior s t (a+32*k) (plan q s u f a n).found := by
  have := e.records
  have := e.list_lo
  have := e.room
  have := e.apart
  have older (z : Word) (lo : a+32*k ≤ z.toNat) (hi : z.toNat < a+32*k+24) :
      t.getMem z = s.getMem z := by
    apply out.frame z (e.outside _ (by omega)) (by omega) (.inl (by omega))
    intro i found
    obtain ⟨l,r,stride,_⟩ := search_found found
    omega
  have readBack (j : ℕ) (hj : j = 24 ∨ j = 28) :
      read v (a+32*k+j) = read s (a+32*k+j) := by
    rw [Alias29.U2752.Signer.OwnerTip.read,Alias29.U2752.Signer.OwnerTip.read,getWord32_eq,getWord32_eq,back.mem]
    · exact e.outside _ (by rw [alignToDword_toNat,small (by omega)]; omega)
    · rw [alignToDword_toNat,small (by omega)]; omega
  constructor
  · apply older <;> rw [small (by omega)] <;> omega
  · apply older <;> rw [small (by omega)] <;> omega
  · refine (done.words (k := a+32*k+24) back.toReturned ⟨by omega,by omega⟩ (by omega) (by omega)
      (by omega) ?_).trans (readBack 24 (.inl rfl))
    intro i eq
    obtain ⟨l,r,stride,_⟩ := search_found eq
    omega
  · split
    next hit => exact out.earlier _ hit
    next miss =>
      refine (done.words (k := a+32*k+28) back.toReturned ⟨by omega,by omega⟩ (by omega) (by omega)
        (by omega) ?_).trans (readBack 28 (.inr rfl))
      intro i eq ne
      rw [back.lookup_eq e] at eq
      exact miss (by rw [eq,show i = a+32*k by omega])
  · intro j hj
    rw [getWord32_eq,getWord32_eq,older] <;> rw [alignToDword_toNat,small (by omega)] <;> omega

#print axioms sameSearch
#print axioms samePlan
#print axioms keep
#print axioms prior
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
