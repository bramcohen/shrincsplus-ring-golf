import Uniform2754TransportBottomDriverRetained
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)

def place {I : Type} : Read I → Read Unit
  | .quarter p i _ => .quarter p i 0
  | .unary p j i d _ => .unary p j i d ()
  | .half p i _ _ => .half p i () ()
  | .owner p i _ _ => .owner p i () ()

def pin : Output K → Output K
  | .nonce k b c _ => .nonce k b c ((a k).q b c).selected
  | .q k b c d _ => .q k b c d ((a k).q b c).selected
  | .pair k b _ => .pair k b ((a k).h b).selected
  | .h k b d _ => .h k b d ((a k).h b).selected

theorem pin_chosen (j : K × Coord) : pin a (chosen a j) = chosen a j := by
  rcases j with ⟨k,⟨b,c,d⟩|⟨b,d⟩⟩ <;> simp only [chosen] <;> split <;> rfl

theorem pin_examined (o : Output K) : examined a (pin a o) := by
  cases o with
  | nonce k b c i | q k b c _ i => exact (a k).quarter_mem ((a k).half_mem (a k).win b) c
  | h k b _ p | pair k b p => exact (a k).half_mem (a k).win b

theorem pin_unique (o s : Output K) (e : place (w.read o) = place (w.read s)) :
    pin a o = pin a s := by
  cases o <;> cases s <;> simp [place,read] at e
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2
    rfl
  · obtain ⟨rfl,rfl,rfl⟩ := w.qinj e.1 e.2.1
    rw [e.2.2]
    rfl
  · obtain ⟨rfl,rfl⟩ := w.uinj e.1 e.2.1
    rw [e.2.2]
    rfl
  · obtain ⟨rfl,rfl⟩ := w.hinj e.1 e.2
    rfl

theorem pin_alias (o : Output K) (seen : examined a o)
    (eq : saved a o = saved a (pin a o)) : o = pin a o := by
  cases o with
  | nonce k b c i =>
    have h := ((a k).q b c).no_alias 7 (by decide) (i:=i) (List.mem_toFinset.mpr seen) ((a k).q b c).mem eq
    rw [h]
    rfl
  | q k b c d i =>
    have h := ((a k).q b c).no_alias d.val (by omega) (i:=i) (List.mem_toFinset.mpr seen) ((a k).q b c).mem eq
    rw [h]
    rfl
  | h k b d i =>
    have h := ((a k).h b).no_alias d.val (by omega) (i:=i) (List.mem_toFinset.mpr seen) ((a k).h b).mem eq
    rw [h]
    rfl
  | pair k b i =>
    have h := ((a k).h b).no_alias 7 (by decide) (i:=i) (List.mem_toFinset.mpr seen) ((a k).h b).mem eq
    rw [h]
    rfl

def addresses (n : ℕ) (o : Output K) : Prop :=
  ∃ b v, ∃ r : Read Half, n = packet b v r ∧ place r = place (w.read o)
theorem same_place (n : ℕ) (o : Output K) (h : w.addresses n o) :
    place (RequestView.parse n) = place (w.read o) := by
  obtain ⟨b,v,r,rfl,h⟩ := h
  rw [RequestView.parse_eq,←h]
  cases r <;> rfl

def target (n : ℕ) : Option Label :=
  if h : ∃ o, w.addresses n o then some (saved a (pin a h.choose)) else none

theorem target_eq (n : ℕ) (o : Output K) (h : w.addresses n o) :
    w.target a n = some (saved a (pin a o)) := by
  have g : ∃ s, w.addresses n s := ⟨o,h⟩
  rw [target,dif_pos g,w.pin_unique a g.choose o
    ((w.same_place n _ g.choose_spec).symm.trans (w.same_place n _ h))]

#print axioms target_eq
#print axioms pin_alias
end
end Uniform2754.Menu.Transport.QueueSite.Layout

