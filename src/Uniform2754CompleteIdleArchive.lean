import Uniform2754ChainRepairPhysicalAnchor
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

theorem stepNone {o : Operation} {l : Lane} {last : Bool}
    (ok : o.agrees l) (none : o.advances last l = .none) :
    o = .idle ∧ l = .none := by
  cases o <;> cases l <;> cases last <;>
    simp_all [Operation.advances,Operation.agrees,Operation.finishes]

theorem noChoice {r : Run} {vs : List Visit} (b : ℕ) (a : Account)
    (h : view r vs = .idle) : choose b a r vs = .idle := by
  by_cases dark : r = .dark
  · cases vs <;> simp [view,choose,dark] at *
    split at h <;> contradiction
  simp only [view,if_neg dark] at h
  split_ifs at h

theorem idleScript (i : Fin n) (a : Account) (ok : compatible g m X z bs us)
    (none : backward g m X z bs us i = .none) :
    z i = .none ∧ ∀ e ∈ script g i m (X i) a bs us, e = .idle := by
  induction bs generalizing us a with
  | nil =>
    cases us with
    | nil => exact ⟨none,by simp [script]⟩
    | cons => contradiction
  | cons b bs ih =>
    cases us with
    | nil => contradiction
    | cons y ys =>
      rw [compatible] at ok
      rw [backward,earlier] at none
      obtain ⟨idle,after⟩ := stepNone (ok.1 i) none
      rw [script]
      refine ⟨(ih a ok.2 after).1,?_⟩
      intro e he
      rcases List.mem_cons.mp he with eq|mem
      · exact eq.trans (noChoice b a idle)
      exact (ih _ ok.2 after).2 e mem

def Archive.occupied (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (u : Archive n) :=
  univ.filter fun i => u.initial g bs T K i ≠ .none

theorem archiveIdle (yes : u.admits B t s g c bs T K x) :
    T ⊆ u.occupied g bs T K ∧
    ∀ i, i ∉ u.occupied g bs T K → ∀ e ∈ u.orders g c bs i, e = .idle := by
  have drop (i : Fin n) (h : i ∉ u.occupied g bs T K) :=
    idleScript i (c i) yes.2.2 (show u.initial g bs T K i = .none by
      simpa [Archive.occupied] using h)
  refine ⟨?_,fun i hi => (drop i hi).2⟩
  intro i hi
  by_contra h
  have z := (drop i h).1
  by_cases mem : i ∈ K <;> simp [terminalLane,hi,mem] at z

#print axioms archiveIdle
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
