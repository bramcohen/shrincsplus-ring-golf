import Uniform2754OrdinaryHistoryWindow
import Uniform2754HighSourceOrderedEventOrdSourceSibling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple
variable (f : FrameOf)

def prefixValue (p : Contacts.Path) (a n : ℕ) :=
  2^n + encode n (turned f p a n)

theorem prefix_next (p : Contacts.Path) (a n : ℕ) :
    prefixValue f p a (n+1) = 2*prefixValue f p a n + (f.turnBit (p.dir (a+n))).toNat := by
  unfold prefixValue
  rw [encode,pow_succ]
  change _ + (2 * encode n (turned f p a n) + (f.turnBit (p.dir (a+n))).toNat) = _
  omega

theorem prefix_div (p : Contacts.Path) (a n t : ℕ) :
    prefixValue f p a (n+t) / 2^t = prefixValue f p a n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,prefix_next,pow_succ',←Nat.div_div_eq_div_mul]
    have e : (2*prefixValue f p a (n+t)+(f.turnBit (p.dir (a+(n+t)))).toNat)/2 =
        prefixValue f p a (n+t) := by
      cases f.turnBit (p.dir (a+(n+t))) <;> simp
      omega
    rw [e,ih]

theorem compatible_turned (p : Contacts.Path) (a G g : ℕ) (b : Bits G)
    (h : turned f p a G = b) :
    Compatible (2^G + encode G b) G g (prefixValue f p a (g+1)) := by
  subst b
  change Compatible (prefixValue f p a G) G g _
  unfold Compatible width
  split
  next hg =>
    have e := prefix_div f p a (g+1) (G-(g+1))
    rw [Nat.add_sub_of_le (show g+1 ≤ G by omega)] at e
    exact e.symm
  next hg =>
    have e := prefix_div f p a G (g+1-G)
    rw [Nat.add_sub_of_le (show G ≤ g+1 by omega)] at e
    exact e

#print axioms compatible_turned
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
