import Uniform2754OrderedNarrow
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

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}


variable {cut d : ℕ}

variable {fee : ℕ → ℚ} {l : Lane} {k' : Fin n} {y : List (Record (Fin n))}
    {vs : List Visit} {a' : Seed}

def skipped (cut : ℕ) (m : Masks) (bs : List ℕ) :=
  ∀ b∈bs, ∀ d∈m b, b+d.val ≠ cut

theorem skipped.zero (dates : calendar s bs) (start : 0<s) : skipped 0 m bs := by
  intro b hb d _
  have := (ascending dates).2 b hb
  omega

theorem skipped.tail (h : skipped cut m (s::bs)) : skipped cut m bs :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem skipped.avoid (h : skipped cut m (s::bs)) (small : s+4 ≤ 36)
    (mem : visit ∈ readRow g s k' (m s) y) : visit.date ≠ cut := by
  have avoid := h s List.mem_cons_self
  generalize m s = ds at avoid mem
  induction ds generalizing y with
  | nil => cases y <;> simp [readRow] at mem
  | cons d ds ih =>
    cases y with
    | nil => simp [readRow] at mem
    | cons r y =>
      rw [readRow] at mem
      rcases List.mem_append.mp mem with here|there
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp here
        simpa [Visit.date,stampVisit,small] using avoid d List.mem_cons_self
      exact ih (fun j hj => avoid j (List.mem_cons_of_mem _ hj)) there

theorem granted {a : Fin n → Contacts.Path}
    (sel : u.selected bs g q f M z R a w)
    (hit : ∃ k, (a k).site (cut+1) = Sibling w cut) : skipped cut u.masks bs := by
  intro b hb d hd eq
  obtain ⟨X,_,_,_,e⟩ := sel
  rw [e] at hd
  simp only [truncate,if_pos hb] at hd
  have bad : Wide.deficit a w R b d := of_decide_eq_true (List.mem_filter.mp hd).2
  unfold Wide.deficit at bad
  rw [eq] at bad
  exact bad (Or.inl hit)
#print axioms skipped.avoid
#print axioms granted
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
