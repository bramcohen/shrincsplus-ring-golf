import Uniform2754TransportQueueSiteCombined
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 550

namespace Inputs

variable (T U : Table) (base : Base) (j : Location)
def key (r : Read Half) : Cell :=
  ⟨packet base (fallback T base) r,by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩

def Consistent (rs : Tape) : Prop := ∀ r ∈ rs,
    publicValue r (label (U (key T base r))) = publicValue r (label (T (key T base r)))
def Stable (rs : Tape) : Prop := ∀ r ∈ rs, key U base r = key T base r

theorem preceding (n : ℕ) (d : Fin 7) (hd : d ∈ down.take n)
    (hi : d.val+1 < 7) : (⟨d.val+1,hi⟩ : Fin 7) ∈ down.take n := by
  by_cases hn : 7 ≤ n
  · rw [List.take_of_length_le (by simp [down,hn])]
    simp [down]
  · have p : ∀ i : Fin 7, ∀ e : Fin 7, e ∈ down.take i.val →
        ∀ h : e.val+1 < 7, (⟨e.val+1,h⟩ : Fin 7) ∈ down.take i.val := by decide +kernel
    exact p ⟨n,by omega⟩ d hd hi

theorem chain {A : Type} (t u : Chain A) (i : A) (first : Read Half)
    (rest : Fin 7 → Read Half) (n : ℕ)
    (initial : key U base first = key T base first)
    (start : publicValue first (label (U (key U base first))) =
      publicValue first (label (T (key T base first))) → u.first i = t.first i)
    (next : ∀ d : Fin 7, u.atDegree (d.val+1) i = t.atDegree (d.val+1) i →
      key U base (rest d) = key T base (rest d))
    (step : ∀ d : Fin 7, publicValue (rest d) (label (U (key U base (rest d)))) =
      publicValue (rest d) (label (T (key T base (rest d)))) →
      u.atDegree d.val i = t.atDegree d.val i)
    (hc : Consistent T U base ((first :: down.map rest).take n)) :
    Stable T U base ((first :: down.map rest).take n) := by
  cases n with
  | zero => simp [Stable]
  | succ n =>
    simp only [List.take_succ_cons,←List.map_take] at hc ⊢
    have e0 := start (by rw [initial]; exact hc _ List.mem_cons_self)
    have e (d : Fin 7) (hd : d ∈ down.take n) : key U base (rest d) = key T base (rest d) := by
      suffices h : ∀ m : ℕ, ∀ l : Fin 7, 6-l.val=m → l ∈ down.take n →
          key U base (rest l) = key T base (rest l) from h _ d rfl hd
      intro m
      induction m with
      | zero =>
        intro l he _
        apply next
        rw [show l.val + 1 = 7 by omega]
        exact e0
      | succ m ih =>
        intro l he hl
        let k : Fin 7 := ⟨l.val+1,by omega⟩
        have hk : k ∈ down.take n := preceding n l hl k.isLt
        have eq := ih k (by simp only [k];omega) hk
        apply next
        exact step k (by rw [eq];exact hc _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨k,hk,rfl⟩)))
    intro r hr
    rcases List.mem_cons.mp hr with rfl|h
    · exact initial
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
    exact e d hd

theorem qkey (b c : Bool) (i : Quarter) (d : Fin 7) :
    key T base (everywhere.read (.q j b c d i)) =
      (⟨(Wire.unary j.1 1 (everywhere.qi j b c) d
        (encode ((everywhere.qchain T base j b c).atDegree (d.val+1) i))).packet,
        Wire.Ring.bound _⟩ : Cell) := by
  have he := fallback_port T base (.q j b c d)
  simp only [field] at he
  apply Fin.ext
  simp only [key,read,packet,he]
  rfl

theorem q (b c : Bool) (i : Quarter) (n : ℕ)
    (hc : Consistent T U base ((everywhere.expand j (.extend b c i)).take n)) :
    Stable T U base ((everywhere.expand j (.extend b c i)).take n) := by
  refine chain T U base (everywhere.qchain T base j b c) (everywhere.qchain U base j b c)
    i (everywhere.read (.nonce j b c i)) (fun d => everywhere.read (.q j b c d i)) n
    rfl (fun e => e) ?_ ?_ hc
  · intro d hd
    simp only [qkey,hd]
  · intro d hd
    rw [Chain.chain _ _ d.isLt,Chain.chain _ _ d.isLt]
    simp only [qchain,steps,dif_pos d.isLt]
    rw [qkey,qkey] at hd
    exact hd


theorem hkey (b : Bool) (p : Half) (d : Fin 7) :
    key T base (everywhere.read (.h j b d p)) =
      (⟨(Wire.unary j.1 0 (everywhere.hu j b) d
        (encode ((everywhere.hchain T base j b).atDegree (d.val+1) p))).packet,
        Wire.Ring.bound _⟩ : Cell) := by
  have he := fallback_port T base (.h j b d)
  simp only [field] at he
  apply Fin.ext
  simp only [key,read,packet,he]
  rfl

theorem pkey (b : Bool) (p : Half) :
    key T base (everywhere.read (.pair j b p)) =
      (⟨(Wire.half j.1 (everywhere.hi j b)
        (encode ((everywhere.qchain T base j b false).atDegree 0 p.1))
        (encode ((everywhere.qchain T base j b true).atDegree 0 p.2))).packet,
        Wire.Ring.bound _⟩ : Cell) := by
  have he (c) := fallback_port T base (.pair j b c)
  simp only [field] at he
  apply Fin.ext
  simp only [key,read,packet,he]
  rfl

theorem mid (b : Bool) (p : Half) (n : ℕ) {s : State}
    (tr : Transfer T U base j s) (v : (s.apply (.consume b p)).Valid)
    (hc : Consistent T U base ((everywhere.expand j (.consume b p)).take n)) :
    Stable T U base ((everywhere.expand j (.consume b p)).take n) := by
  have hp := (v.mid b p).mp (by simp [State.apply])
  have he (c : Bool) : Event.extend b c (pick p c) ∈ s.history := by
    have m := (v.ext b c _).mpr (member (v.child b) hp c)
    simpa [State.apply] using m
  have hl := tr.q (he false) 0 (by decide)
  have hr := tr.q (he true) 0 (by decide)
  simp only [pick,ite_false,ite_true,Bool.false_eq_true] at hl hr
  refine chain T U base (everywhere.hchain T base j b) (everywhere.hchain U base j b)
    p (everywhere.read (.pair j b p)) (fun d => everywhere.read (.h j b d p)) n
    ?_ ?_ ?_ ?_ hc
  · simp only [pkey,hl,hr]
  · intro e
    rw [pkey,pkey] at e
    exact e
  · intro d hd
    simp only [hkey,hd]
  · intro d hd
    rw [Chain.chain _ _ d.isLt,Chain.chain _ _ d.isLt]
    simp only [hchain,steps,dif_pos d.isLt]
    rw [hkey,hkey] at hd
    exact hd

theorem top (p : Half × Half) (n : ℕ) {s : State} (vs : s.Valid)
    (tr : Transfer T U base j s) (v : (s.apply (.offer p)).Valid) :
    Stable T U base ((everywhere.expand j (.offer p)).take n) := by
  have hp := (v.offers p).mp (by simp [State.apply])
  have he (b : Bool) : Event.consume b (pick p b) ∈ s.history := by
    have m := (v.mid b _).mpr ((v.linked b) ▸ member v.root hp b)
    simpa [State.apply] using m
  have hl := tr.mid vs (he false) 0 (by decide)
  have hr := tr.mid vs (he true) 0 (by decide)
  simp only [pick,ite_false,ite_true,Bool.false_eq_true] at hl hr
  intro r hm
  rw [List.mem_singleton.mp (List.mem_of_mem_take hm)]
  have heq (V : Table) (b : Bool) (z : Half) :
      fallback V base (.top j.1 j.2 b) z = (everywhere.hchain V base j b).atDegree 0 z :=
    congrFun (fallback_port V base (.top j b)) z
  apply Fin.ext
  change (Wire.Root.mk j.1 j.2 (encode (fallback U base (.top j.1 j.2 false) p.1))
    (encode (fallback U base (.top j.1 j.2 true) p.2))).packet =
    (Wire.Root.mk j.1 j.2 (encode (fallback T base (.top j.1 j.2 false) p.1))
    (encode (fallback T base (.top j.1 j.2 true) p.2))).packet
  simp only [heq,hl,hr]


def Closed (s : State) : Prop := ∀ n, Consistent T U base ((Full j s).take n) →
    Stable T U base ((Full j s).take n)

theorem close {s : State} (v : s.Valid) (old : Closed T U base j s) {ev}
    (next : (s.apply ev).Valid) : Closed T U base j (s.apply ev) := by
  intro count
  have e : Full j (s.apply ev) = Full j s ++ everywhere.expand j ev := by
    cases ev <;> simp [Full,issued,State.apply]
  rw [e]
  by_cases hl : count ≤ (Full j s).length
  · rw [List.take_append_of_le_length hl]
    exact old count
  · rw [List.take_append,List.take_of_length_le (le_of_not_ge hl)]
    intro hc
    have tr : Transfer T U base j s := ⟨fun r hr => hc _ (List.mem_append_left _ hr)⟩
    have hnew : Consistent T U base ((everywhere.expand j ev).take (count-(Full j s).length)) :=
      fun r hr => hc r (List.mem_append_right _ hr)
    intro r hr
    rcases List.mem_append.mp hr with hm|hm
    · have h0 := old (Full j s).length
      rw [List.take_length] at h0
      exact h0 tr.step r hm
    · cases ev with
      | extend b c i => exact q T U base j b c i _ hnew r hm
      | consume b p => exact mid T U base j b p _ tr next hnew r hm
      | offer p => exact top T U base j p _ v tr next r hm

theorem walk_closed (t : Chains) (stop : State → Bool) (fuel : ℕ)
    (z : State) (v : z.Valid) (old : Closed T U base j z) :
    Closed T U base j (t.walk stop fuel z) := by
  induction fuel generalizing z with
  | zero => exact old
  | succ n ih =>
    rw [Chains.walk]
    split
    · exact old
    split
    · exact old
    · rename_i r hr
      have vr := z.next_valid v hr
      have new := close T U base j v old vr
      dsimp only
      split
      · exact ih _ vr new
      · exact new

variable {K : Type} [Fintype K] [DecidableEq K] (w : Layout K)
  (p : K → Policy) (h : w.Won T base p) (s : Schedule w (w.winners T base p h))

theorem physical (f : Visit w) (hf : f.stopped T base ∈ s.loss)
    {x : K × Coord → Label}
    (hx : x ∈ box (w.build (accepted (w.winners T base p h)) (w.runSetup T base p h s)).excluded)
    (obs : w.observes (accepted (w.winners T base p h)) (w.runSetup T base p h s) x U) :
    ∀ r ∈ f.prefixReads T base, key U base r = key T base r ∧
      publicValue r (label (U (key U base r))) = publicValue r (label (T (key T base r))) := by
  let a := accepted (w.winners T base p h)
  let u := w.runSetup T base p h s
  have c : Consistent T U base (f.prefixReads T base) := by
    intro r hr
    have askedR : r ∈ w.requests a u (original (w.build a u)) := by
      change r ∈ w.requests a (s.setup base (fallback T base)
        (w.answers T base p h s (fallback T base))) _
      rw [s.eq]
      apply s.order.mem_iff.mpr
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨f.stopped T base,hf,by rw [f.exact_reads]; exact hr⟩)
    obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hr)
    have eq := w.outside_read a u T f.separate (ext_slot f.loc e hm) askedR hx
      (w.observed_start T base p h s (fallback T base)) obs
    have he (y) : (w.build a u).cell y r = key T base r := Fin.ext
      (w.ext_key a u T base f.loc f.separate (fun _ => rfl) rfl y e hm)
    unfold reducedAt at eq
    rw [he,he] at eq
    exact eq
  have init : Closed T U base f.loc start := by
    intro n _
    simp [Stable,Full,issued,start]
  have cl : Closed T U base f.loc (outcome T base f.loc f.rule) :=
    walk_closed T U base f.loc _ _ _ _ State.initial init
  have same : Stable T U base (f.prefixReads T base) := cl _ c
  intro r hr
  exact ⟨same r hr,by rw [same r hr];exact c r hr⟩
#print axioms physical
end Inputs
end
end Uniform2754.Menu.Transport.QueueSite.Layout
