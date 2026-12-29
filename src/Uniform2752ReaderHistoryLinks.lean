import Uniform2752ReaderFirstIndex
import Uniform2752ReaderRoute
import Uniform2752ReaderForward

/-! The saved indices for a double or triple are the first reads
found in the ordered prefix. The forward function uses the actual
response at the saved index. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Route
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open ReadLog
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {sz : Sizes} {D : Type} (s : Route sz)
    (p : Service sz D) (t : Raw sz Bool) (x : D → Label) (o : Message → Lookup)
    (k : ℕ → ℕ) (n : ℕ)

def Follows : Prop :=
  (∀ i < n, ∀ q, Fresh p t x i q → Plain q →
    k i = (s.quote (logAt p t x o i) q).bid.rate.k) ∧
  (∀ i < n, k i ≤ 1 ∨ ∃ q, Fresh p t x i q ∧ Plain q)

theorem earlier (ok : s.Follows p t x o k n) {i : ℕ} (hi : i < n)
    {r : Query} (hr : Fresh p t x i r)
    {kind : Stage} (kind_ok : kind = .tipStart ∨ kind = .keyStart ∨ kind = .keyMiddle)
    {test : Query → List (Entry sz) → Prop}
    (h : s.Before (logAt p t x o i) kind r test) :
    ∃ j < i, k j = 0 ∧ ReadLog.follow p t x s.link j = i ∧
      ∃ q, Fresh p t x j q ∧ test q (logAt p t x o j) := by
  obtain ⟨q,w,pre,tail,hq,stage,link,eq,miss,good⟩ := h
  obtain ⟨j,lt,fresh,atj,answer⟩ := locate p t x o q w tail miss i pre eq
  refine ⟨j,lt,?_,follow_eq p t x s.link fresh hr (by rw [answer, link]),q,fresh,?_⟩
  · rw [ok.1 j (lt.trans hi) q fresh hq]
    exact s.saved _ q (by rw [stage]; exact kind_ok)
  · rw [atj]
    exact good

theorem ordered (ok : s.Follows p t x o k n) :
    Forward.Ordered k n (ReadLog.follow p t x s.link) := by
  intro i hi
  rcases ok.2 i hi with small | ⟨r, hr, plain⟩
  · exact Or.inl small
  have prices := s.costs (logAt p t x o i) r
  dsimp only at prices
  rw [← ok.1 i hi r hr plain] at prices
  rcases prices with small | ⟨two,h⟩ | ⟨three,h⟩
  · exact Or.inl small
  · unfold prior at h
    obtain ⟨j,lt,z,e,_⟩ := s.earlier p t x o k n ok hi hr (Or.inl rfl) h
    exact Or.inr (Or.inl ⟨two,j,lt,z,e⟩)
  · unfold triple at h
    obtain ⟨j,lt,z,e,q,fresh,pre⟩ :=
      s.earlier p t x o k n ok hi hr (Or.inr (Or.inr rfl)) h
    unfold prior at pre
    obtain ⟨l,lt',z',e',_⟩ :=
      s.earlier p t x o k n ok (lt.trans hi) fresh (Or.inr (Or.inl rfl)) pre
    exact Or.inr (Or.inr ⟨three,j,lt,z,e,l,lt',z',e'⟩)

end
end Uniform2754.Compiler.Tape.ReaderService.Route
