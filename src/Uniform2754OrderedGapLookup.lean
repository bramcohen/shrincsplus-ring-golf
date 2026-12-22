import Uniform2754OrderedGapLanding
import Uniform2754OrderedGapOpeningVerify
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


namespace Lookup

abbrev Index := Position ℕ Bool
abbrev Locate := Paired.Window → ℕ → Index

def label (q : Paired.Window) (p : ℕ) : Bool × Paired.Window :=
  (decide (2 ≤ p%4),arrive q (p/4) (decide (p%2 = 1)))

theorem label_slot (q : Paired.Window) (z : Port) (d : ℕ) :
    label q (slot z d) = (z.1,arrive q d z.2) := by
  rcases z with ⟨a,b⟩
  have h : (slot (a,b) d)/4 = d := by
    cases a <;> cases b <;> simp [slot] <;> omega
  have x : decide (2 ≤ slot (a,b) d % 4) = a := by
    cases a <;> cases b <;> simp [slot]
    omega
  have y : decide (slot (a,b) d % 2 = 1) = b := by
    cases a <;> cases b <;> simp [slot] <;> omega
  simp only [label,h,x,y]

def query (N : ℕ) (items : ℕ → Team) (loc : Locate) (q : Paired.Window) (p : ℕ) :=
  let j := loc q p
  let team := items j.1
  let band := selectBand team j.2.1
  if j.1 < N ∧ j.2.2 < band.size ∧ label q p = (team.seen,band.atZ team.row j.2.2)
  then stateDigit band.packed j.2.2 else 0

def find (loc : Locate) (j : Position Paired.Window Port) := loc j.1 (slot j.2.1 j.2.2)

variable {N : ℕ} {items : ℕ → Team} {loc : Locate} {T : Finset Paired.Window}

theorem small (q : Paired.Window) (p : ℕ) : query N items loc q p ≤ 2^104 := by
  unfold query
  dsimp only
  split
  · rw [stateDigit,Replay.digit_limb]
    exact (Nat.mod_lt _ (by decide : 0 < 2^104)).le
  exact Nat.zero_le _

theorem fits (normal : ∀ q ∈ T, q.k = 0 ∧ q.tx = 0) :
    Sheet.Fits (landed T (query N items loc)) (teamSheet (range N) items) (find loc) := by
  apply landed_fits _ _ normal
  intro j hj
  have nz := (mem_filter.mp hj).2
  change query N items loc j.1 (slot j.2.1 j.2.2) ≠ 0 at nz
  simp only [landed,teamSheet,find,query,label_slot] at nz ⊢
  split at nz
  · rename_i h
    refine ⟨mem_sigma.mpr ⟨mem_range.mpr h.1,mem_sigma.mpr
      ⟨mem_univ _,mem_range.mpr h.2.1⟩⟩,h.2.2,?_⟩
    rw [if_pos h]
  exact False.elim (nz rfl)

#print axioms fits
end Lookup

namespace Opening

def advance (L : Ledger) (n u a N : ℕ) (items : ℕ → Team) : Ledger :=
  ⟨range N,items,roll L.rows L.items n u a L.carry⟩

def attach (cut : ℕ) (keep rows : ℕ → ℕ) (N : ℕ) (items : ℕ → Team)
    (loc : Lookup.Locate) :=
  scanNat (fun k => if keep k = 0 then true else
    scanNat (fun p => Nat.ble (stateDigit (rows k) p)
      (Lookup.query N items loc (target k) p)) (4*(k+1))) (cut+1)

variable {cut N : ℕ} {keep mask rows : ℕ → ℕ} {items : ℕ → Team} {loc : Lookup.Locate}

theorem attached (ok : attach cut keep rows N items loc = true) :
    Sheet.Fits (landed (targets cut keep) (read rows))
      (teamSheet (range N) items) (Lookup.find loc) := by
  have normal : ∀ q ∈ targets cut keep, q.k = 0 ∧ q.tx = 0 := by
    intro q h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact ⟨rfl,rfl⟩
  have links := Lookup.fits (N:=N) (items:=items) (loc:=loc) normal
  apply landed_fits _ _ normal
  rintro ⟨q,z,d⟩ h
  obtain ⟨hkey,nz⟩ := mem_filter.mp h
  obtain ⟨hq,hd⟩ := mem_sigma.mp hkey
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  have hd' : d ≤ k := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hd).2)
  obtain ⟨hk',alive⟩ := mem_filter.mp hk
  unfold attach at ok
  have a := scanNat_read ok k (mem_range.mp hk')
  simp only [if_neg (Nat.ne_of_gt alive)] at a
  have le := Nat.le_of_ble_eq_true (scanNat_read a (slot z d) (slot_lt z hd'))
  have active : (⟨target k,z,d⟩ : Position Paired.Window Port) ∈
      (landed (targets cut keep) (Lookup.query N items loc)).active := by
    refine mem_filter.mpr ⟨hkey,?_⟩
    exact (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero nz) le).ne'
  exact ⟨links.into _ active,links.same _ active,le.trans (links.bound _ active)⟩

theorem next_of_checks (P : Policy) (hu : Width u) (hn : n ≤ 73)
    (hc : cut ≤ n) (limit : cut ≤ 24) (one : ∀ k ≤ cut, keep k ≤ 1)
    (ok : verify n u cut keep mask rows = true)
    (connect : attach cut keep rows N items loc = true) :
    (ledger n u cut keep mask).Next
      (advance (ledger n u cut keep mask) n u 0 N items)
      n u 0 (policy cut keep P) := by
  exact ⟨ready keep mask P hu hn hc limit,rfl,targets cut keep,read rows,
    Lookup.find loc,checked hc one ok,attached connect⟩

#print axioms next_of_checks
end Opening

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
