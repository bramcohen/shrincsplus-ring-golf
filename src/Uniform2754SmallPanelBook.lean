import Uniform2754SmallPanelRapid
namespace Uniform2754.Small.Panel.Book
open ChainCompact ChainCompact.Full
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000

def line (q u b k : ℕ) := upto (if b=0 then 0 else Page.cap q-k) (accelerated q u b k)
def page (q u b : ℕ) := upto (min 8 (Page.cap q)) (line q u b)
def front (q u : ℕ) := upto 4 (page q u)
def back (q : ℕ) := upto 5 fun j => page q 16 (5+j)
def complete (q : ℕ) := front q 16 && front q 32 && front q 64 && back q

theorem line_eq (q u b k : ℕ) : line q u b k = sectionAt q u b k := by
  unfold line sectionAt
  apply congrArg
  funext x
  exact stripeEq _ _ _ _ _

theorem page_eq (q u b : ℕ) : page q u b = pageAt q u b := by
  unfold page pageAt
  apply congrArg
  funext k
  exact line_eq _ _ _ _

theorem expand {q : ℕ} (h : complete q = true) (u b : ℕ) (std : Standard q u b) :
    pageAt q u b = true := by
  rw [←page_eq]
  simp only [complete,Bool.and_eq_true] at h
  obtain ⟨_,_,hu,hb,hr⟩ := std
  by_cases early : b < 5
  · rcases hu with rfl|rfl|rfl
    · exact atIndex h.1.1.1 b (by omega)
    · exact atIndex h.1.1.2 b (by omega)
    · exact atIndex h.1.2 b (by omega)
  · have e := hr.resolve_left early
    subst u
    have f : page q 16 (5+(b-5)) = true := atIndex h.2 (b-5) (by omega)
    rwa [show 5+(b-5)=b by omega] at f
#print axioms expand
end Uniform2754.Small.Panel.Book
