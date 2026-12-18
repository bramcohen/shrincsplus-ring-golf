import Uniform2754ChainRepairPhysicalProductRanks
import Uniform2754ChainRepairPhysicalShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

def holesRow (j : Fin 11) (Y : Fin n → Run) (y : Paired.Row (Fin n) j) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d =>
    decide (¬∃ i∈participants Y,digitAt j.val y.2 (4*j.val+d.val) <
      ((Y i).atSlot d.val).bid (digitAt j.val y.2 (4*j.val+d.val))
        (digitAt j.val (y.1 i) (4*j.val+d.val)))

theorem rowEq (v : DrawRanks n) (j : Fin 11) (Y : Fin n → Run) :
    holes (4*j.val) v (participants Y) Y = holesRow j Y (rankRow (symbols v) j) := by
  have k (x : Rank) (d : Fin 4) :
      digit x (4*j.val+d.val) = digitAt j.val ((splitRanks x).1 j) (4*j.val+d.val) :=
    ordinaryAt _ _ j (by omega)
  simp only [holes,holesRow,k,symbols,rankRow]
  <;> rfl

def eventAt (u : Archive n) (j : Fin 11) (y : Paired.Row (Fin n) j) :=
  Contacts.Masks.ind (u.masks (4*j.val)=holesRow j (fun i => u.tracks i (4*j.val)) y)

def columns (bs : List ℕ) := univ.filter fun j : Fin 11 => 4*j.val∈bs

def markedRate (bs : List ℕ) (u : Archive n) :=
  ∏ j∈columns bs,avg (eventAt u j)

theorem aligned (dates : calendar s bs) : ∀ d∈bs,∃ j : Fin 11,d=4*j.val := by
  induction bs generalizing s with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨rfl,stop,next⟩ := dates
    have earlier : ∃ i : Fin 11,d=4*i.val := by
      cases ds with
      | nil =>
        rw [calendar] at next
        exact ⟨8,by change d=4*8;omega⟩
      | cons t ts =>
        obtain ⟨i,e⟩ := ih next t List.mem_cons_self
        rw [calendar] at next
        exact ⟨⟨i.val-1,by omega⟩,by dsimp;omega⟩
    exact List.forall_mem_cons.mpr ⟨earlier,ih next⟩

theorem observed (v : DrawRanks n) (dates : calendar s bs) (dark : ∀ d,d∉bs → u.masks d=[]) :
    Contacts.Masks.ind (u.masks=fullMask v bs u.tracks) =
      productTest (eventAt u) ((readRanks n) v).1 (columns bs) := by
  change _ = productTest (eventAt u) (symbols v) (columns bs)
  unfold productTest
  rcases Classical.em (u.masks=fullMask v bs u.tracks) with e|e
  · rw [prod_eq_one (fun j hj => ?_)]
    · simp [Contacts.Masks.ind,e]
    have mem := (mem_filter.mp hj).2
    simp [eventAt,Contacts.Masks.ind,e,fullMask,mem,rowEq]
  have missing : ∃ j∈columns bs,u.masks (4*j.val)≠
      holesRow j (fun i => u.tracks i (4*j.val)) (rankRow (symbols v) j) := by
    by_contra! h
    apply e
    funext d
    by_cases z : d∈bs
    · obtain ⟨j,rfl⟩ := aligned dates d z
      rw [fullMask,if_pos z,rowEq]
      exact h j (mem_filter.mpr ⟨mem_univ _,z⟩)
    rw [dark d z,fullMask,if_neg z]
  obtain ⟨j,m,h⟩ := missing
  rw [prod_eq_zero m (by simp [eventAt,Contacts.Masks.ind,h])]
  simp [Contacts.Masks.ind,e]

theorem meanObserved (dates : calendar s bs) (dark : ∀ d,d∉bs → u.masks d=[]) :
    avg (fun v => Contacts.Masks.ind (u.masks=fullMask v bs u.tracks)) = markedRate bs u := by
  simp_rw [fun v => observed v dates dark]
  exact (averageRanks (fun r => productTest (eventAt u) r (columns bs))).trans (productMean _ _)

#print axioms meanObserved
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

