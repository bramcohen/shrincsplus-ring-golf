import Uniform2754ChainOrderedProofShield
import Uniform2754OrderedOwnerDirect
import Uniform2754OrderedLaneAge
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


namespace Offers

open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}



open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered (tracked away deferred beforeTurn)
variable {a : Contacts.Path} {h v d : ℕ}

def leaves (w : Contacts.Path) (i d : ℕ) :=
  ∀ u ≤ d, (Reentry.Partial.frame w i).turnBit (w.dir (i+1+u)) = true ↔ u=d

theorem lowerTarget (p : leaves w i d) (hd : d < h) :
    ∃ z : ℤ, size h < z ∧ z < 2*size h ∧
      (Reentry.Partial.frame w i).atSite h (w.site (i+1+h)) z := by
  obtain ⟨z,lo,hi,e⟩ := tracked (Reentry.Partial.origin w i) d ((p d le_rfl).mpr rfl) hd
  have u : 0 < (2:ℕ)^(h-(d+1)) := by positivity
  rw [pow_succ] at hi
  refine ⟨z,?_,?_,e⟩
  · unfold Geometry.size;exact_mod_cast (show 2^h < z by omega)
  unfold Geometry.size;exact_mod_cast (show z < 2*2^h by omega)

theorem noNearAlias (p : leaves w i d) (hd : d < j) (small : j ≤ 8)
    (m : markAt a w i j (size j)) (hit : AliasSite (a.site (i+1+h)) (w.site (i+1+h))) :
    10 ≤ h := by
  rcases returnAlias m small hit with ⟨eq,_⟩|⟨lo,b⟩
  · subst h
    obtain ⟨z,l,u,t⟩ := lowerTarget p hd
    have lim := size_mono small
    change size j ≤ 256 at lim
    have e := m.2.2
    change (Reentry.Partial.frame w i).atSite j (a.site (i+1+j)) (1024+size j) at e
    cases h : (Reentry.Partial.frame w i).reverse <;> rcases hit with hit|hit
    all_goals
      simp only [FrameOf.atSite,Geometry.orient,h,Bool.false_eq_true,↓reduceIte,Geometry.same] at e hit t
      omega
  have pos := size_pos j
  by_contra! bad
  have := b (by omega)
  omega

theorem lowerSibling (p : leaves w i d) (ne : h ≠ d) :
    ∃ z : ℤ, size (h+1) < z ∧ z < 2*size (h+1) ∧
      (Reentry.Partial.frame w i).atSite (h+1) (Sibling w (i+1+h)) z := by
  have q : ∃ u, away (Reentry.Partial.frame w i) u h (Sibling w (i+1+h)) := by
    rcases lt_or_gt_of_ne ne with b|b
    · exact ⟨h,beforeTurn (Reentry.Partial.origin w i) (by
        have := mt (p h b.le).mp ne
        simpa using this)⟩
    exact ⟨d,deferred (Reentry.Partial.origin w i) ((p d le_rfl).mpr rfl) b⟩
  obtain ⟨u,z,l,r,v⟩ := q
  have : 0 < (2:ℕ)^(h-u) := by positivity
  rw [pow_succ _ (h+1)] at r
  refine ⟨z,?_,?_,v⟩
  · unfold Geometry.size;exact_mod_cast (show 2^(h+1) < z by omega)
  unfold Geometry.size;exact_mod_cast (show z < 2*2^(h+1) by omega)
theorem nearInactive (p : leaves w i d) (hd : d < j) (small : j ≤ 8)
    (m : markAt a w i j (size j)) (lim : h ≤ 10) :
    a.site (i+1+h) ≠ w.site (i+1+h) := by
  induction h with
  | zero =>
    intro eq
    have u := returnCenter m (by omega) (by decide : 0 ≤ 9) eq
    omega
  | succ h ih =>
    intro eq
    rw [←Nat.add_assoc,a.follows,w.follows] at eq
    have u := noNearAlias p hd small m (aliasNeeded (ih (by omega)) eq)
    omega
#print axioms nearInactive
#print axioms noNearAlias
#print axioms lowerSibling
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
