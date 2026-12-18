import TrioWire
import TrioWitness
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section

theorem readNext (p : Path) (n : ℕ) (hn : n+1 ≤ 44) :
    read p (n+1) = 2 * read p n + read p (n+1)%2 := by
  have h := quotient p hn
  rw [pow_one] at h
  rw [←h,Nat.div_add_mod]

theorem parentIn (p : Path) (r : ℕ) (hr : r < 14)
    (start : ownerAt 16 (tag p 0) r = read p (offset r)%2049)
    (d : ℕ) (hd : d ≤ width 16 r) (ok : r < 13 ∨ d ≤ 2) :
    pos 16 (tag p 0) r d = read p (offset r + d)%2049 := by
  induction d with
  | zero => exact start
  | succ d ih =>
    change step 16 r d (pos 16 (tag p 0) r d) (Whole2049.bit (tag p 0) (code 16 r) d) =
      read p (offset r + d + 1)%2049
    have ex : ¬(r=13 ∧ d+1=width 16 r) := by
      rintro ⟨rfl,h⟩
      change d+1=3 at h
      omega
    have lim := offLe hr
    rw [nextOffset] at lim
    have e := readNext p (offset r+d) (by omega)
    rw [step,if_neg ex,ih (by omega) (by omega),wireBit p hr hd,←Nat.mod_add_mod,
      Nat.mul_mod_mod,Nat.mod_add_mod,←e]

theorem rootIn (p : Path) (r : ℕ) (hr : r < 14) :
    ownerAt 16 (tag p 0) r = read p (offset r)%2049 := by
  induction r with
  | zero =>
    rw [unpack p (by decide),chunk]
    change p.1.val%16 = (p.1.val%16*2^0+0)%2049
    omega
  | succ r ih =>
    rw [nextOffset]
    exact parentIn p r (by omega) (ih (by omega)) _ le_rfl (.inl (by omega))

theorem actual (p : Path) (r d : ℕ) (hr : r < 14) (hd : d < width 16 r) :
    pos 16 (tag p 0) r d = read p (offset r + d)%2049 := by
  apply parentIn p r hr (rootIn p r hr) d hd.le
  by_cases e : r=13
  · subst r; change d < 3 at hd; exact .inr (by omega)
  · exact .inl (by omega)

def Site (p : Path) (t : Mark) (suffix : ℕ) : Prop :=
  ∃ r d, r < 14 ∧ d < width 16 r ∧ suffix = 2^(44-(offset r+d+1)) ∧
    pos 16 (tag p 0) r d = t.parent.val ∧ Whole2049.bit (tag p 0) (code 16 r) d = t.bit.val

def visits (tail : ℕ) (p : Path) : List Mark → Prop
  | [] => True
  | t::l => Site p t (size tail l) ∧ visits tail p l

theorem readSites (tail : ℕ) (p : Path) (l : List Mark) (h : visits tail p l) :
    marked tail (wire p).val l := by
  induction l with
  | nil => exact True.intro
  | cons t l ih =>
    rw [visits] at h
    obtain ⟨⟨r,d,hr,hd,e,hp,hb⟩,hl⟩ := h
    rw [marked,e]
    rw [actual p r d hr hd] at hp
    rw [wireBit p hr hd] at hb
    have lim := offLe hr
    rw [nextOffset] at lim
    have q := quotient p (show offset r + d + 1 ≤ 44 by omega)
    rw [pow_one] at q
    exact ⟨(congrArg (fun a : ℕ => a%2049) q).trans hp,hb,ih hl⟩

def realizes (p : Path) (r : Pattern) :=
  (if r.same then p.1.val%16 = r.start.val else p.1.val%16 ≠ r.start.val) ∧
  visits r.rest p r.marks
theorem toWire {p : Path} {r : Pattern} (h : realizes p r) : possible r (wire p) := by
  unfold possible wire
  rw [origin]
  exact ⟨h.1,readSites _ _ _ h.2⟩
#print axioms actual
#print axioms toWire
end
end Short2755.Primary.Trio.Joint
