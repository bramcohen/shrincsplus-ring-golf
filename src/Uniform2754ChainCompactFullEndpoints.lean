import Uniform2754ChainCompactFullSupply
namespace Uniform2754.ChainCompact.Full
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 200000

def vertex (q b : ℕ) (s : Mix.State) (high : Bool) : Mix.State :=
  {s with w := if high then Page.span q b s else 0}

theorem check_vertex (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i : ℕ) (h : Bool) :
    accepts blob p q u b (vertex q b s h) i h = accepts blob p q u b s i h := by
  rfl

theorem vertex_supported (p : Page.Store) (q b : ℕ) (s : Mix.State) (hs : Page.support p q b s)
    (h : Bool) (live : Page.present p q b s h) :
    Page.support p q b (vertex q b s h) := by
  have cnt := hs.2.1
  have w := hs.2.2.2.2.1
  have lim : s.k+s.x+s.y+s.h+Page.span q b s ≤ Page.cap q := by
    unfold Mix.count at cnt
    unfold Page.span End.endWidth End.used
    split <;> omega
  have hw := Page.supported _ _ _ _ hs
  refine ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1, ?_, ?_⟩
  · unfold Mix.count at cnt
    simp only [Mix.count,vertex]
    split <;> omega
  · intro hb
    simp [vertex,Page.first_width q b s (by omega)]
  · intro hb
    change ((if h then Page.span q b s else 0) = 0 ∨
      (if h then Page.span q b s else 0) < Page.span q b s → Page.present p q b s false) ∧
      (0 < (if h then Page.span q b s else 0) → Page.present p q b s true)
    cases h
    · exact ⟨fun _ => live,by simp⟩
    · refine ⟨?_,fun _ => live⟩
      intro h0
      apply (hs.2.2.2.2.2 hb).1
      simp at h0
      omega

def validAt (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (h : Bool) :=
  let v := vertex q b s h
  if 2^52 ≤ Page.code p q b s h then
    supplied blob p q u b v &&
      (List.range 66).all (fun i => Batch.test blob p q u b v i h)
  else true

theorem at_vertex (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (h : Bool) (live : Page.present p q b s h)
    (ok : validAt blob p q u b s h = true) :
    ChainDetailed.Available blob p q u b (vertex q b s h) ∧
      ∀ i < 66, accepts blob p q u b s i h = true := by
  unfold validAt at ok
  simp only [show 2^52 ≤ Page.code p q b s h from live,if_true,Bool.and_eq_true] at ok
  refine ⟨available _ _ _ _ _ _ ok.1,?_⟩
  intro i hi
  have a := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  rwa [Batch.test_eq _ _ _ _ _ _ _ _ hi,check_vertex] at a

theorem complete (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (hs : Page.support p q b s) (hb : b < 11)
    (ok : ∀ h, validAt blob p q u b s h = true) :
    ChainDetailed.Available blob p q u b s ∧
      ∀ i < 66, ∀ h, Page.present p q b s h → accepts blob p q u b s i h = true := by
  have bound := Page.supported _ _ _ _ hs
  have lim := hs.2.1
  unfold Mix.count Page.cap at lim
  have live := hs.2.2.2.2.2 (by omega)
  have get (h : Bool) (e : Page.present p q b s h) := at_vertex blob p q u b s h e (ok h)
  refine ⟨?_, fun i hi h e => (get h e).2 i hi⟩
  by_cases he : s.w=Page.span q b s ∧ 0<s.w
  · have v : vertex q b s true = s := by simp [vertex,←he.1]
    exact v ▸ (get true (live.2 he.2)).1
  have low := (get false (live.1 (by omega))).1
  intro t ht l hl hd
  have t₀ : t ≤ q-Mix.count (vertex q b s false)+(vertex q b s false).w := by
    unfold Mix.count at ht
    simp only [Mix.count,vertex]
    omega
  have e := low t t₀ l hl hd
  refine ⟨?_,e.2.1,?_⟩
  · intro hz cond
    apply e.1 hz
    intro t1 l0
    have r := cond t1 l0
    unfold Mix.count at r
    simp [vertex,Mix.count]
    omega
  · intro t1 l0 hw
    have hi := (get true (live.2 hw)).1
    have cnt := (vertex_supported p q b s hs true (live.2 hw)).2.1
    unfold Mix.count Page.cap at cnt
    have t₁ : t ≤ q-Mix.count (vertex q b s true)+(vertex q b s true).w := by
      unfold Mix.count at ht
      simp only [Mix.count,vertex,if_true] at cnt ⊢
      omega
    exact (hi t t₁ l hl hd).2.2 t1 l0 (by simp [vertex]; omega)

#print axioms complete
end Uniform2754.ChainCompact.Full
