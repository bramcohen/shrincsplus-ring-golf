import Uniform2754OrderedGapOpeningRoutes
import Uniform2754OrderedGapFastBand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


def Team.fastSent (b : Team) (n u a : ℕ) :=
  (b.left.fastForward n u a b.cutoff b.row b.seen +
   b.right.fastForward n u a b.cutoff b.row b.seen) &&&
    reserveMask (Book.offset b.row.k b.cutoff) b.mask

theorem Team.fastSent_eq (b : Team) (n u a : ℕ) : b.fastSent n u a = b.sent n u a := by
  simp only [Team.fastSent,Band.fastForward_eq,Team.sent,Team.total]

def scanNat (p : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && p i)

theorem scanNat_read {p : ℕ → Bool} {l : ℕ} (h : scanNat p l = true) (k : ℕ) (hk : k < l) :
    p k = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    change (scanNat p l && p l) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases e : k = l
    · exact e.symm ▸ hb
    exact ih ha (by omega)

namespace Opening

def read (rows : ℕ → ℕ) (q : Paired.Window) := stateDigit (rows q.x)

def packedTest (k X row : ℕ) :=
  let N := 4*(k+1)
  let flags := repeatLane N (2^255)
  let tgt := Replay.fastPack 256 (fun d => stateDigit row d * 2^129) N
  Nat.beq ((flags + tgt - strip X (Book.offset k 0) N) &&& flags) flags

theorem packedTest_ok {k X row : ℕ} (h : packedTest k X row = true) :
    singleCheck k X (stateDigit row) := by
  have e (N : ℕ) (f : ℕ → ℕ) : Replay.fastPack 256 f N =
      Radix.encode _root_.Uniform2754.Small.Packed.Columns.base N f := by
    rw [Replay.fastPack_eq,Replay.pack_eq]
    rfl
  simp only [packedTest,e] at h
  unfold singleCheck _root_.Uniform2754.Small.Packed.Columns.covers
  exact Nat.eq_of_beq_eq_true h

def verify (n u cut : ℕ) (keep mask rows : ℕ → ℕ) :=
  scanNat (fun k => if keep k = 0 then true else
    packedTest k ((team n u cut keep mask k).fastSent n u 0) (rows k)) (cut+1)

variable {cut : ℕ} {keep mask rows : ℕ → ℕ}

theorem checked (hc : cut ≤ n) (one : ∀ k ≤ cut, keep k ≤ 1)
    (ok : verify n u cut keep mask rows = true) :
    Routing n (sources n u cut keep mask) (fun j => (team n u cut keep mask j.1).row)
      (fun j => (team n u cut keep mask j.1).sent n u 0) (fun j => j.2)
      (targets cut keep) (read rows) := by
  apply routing keep mask hc one
  · intro k _ d _
    rw [read,stateDigit,Replay.digit_limb]
    exact (Nat.mod_lt _ (by decide : 0 < 2^104)).le
  intro k hk
  obtain ⟨a,b⟩ := mem_filter.mp hk
  unfold verify at ok
  have h := scanNat_read ok k (mem_range.mp a)
  simp only [if_neg (Nat.ne_of_gt b),Team.fastSent_eq] at h
  rw [read,show (target k).x = k by rfl]
  exact packedTest_ok h

#print axioms checked
end Opening

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
