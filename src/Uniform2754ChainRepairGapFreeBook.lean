import Uniform2754ChainRepairGapExactCut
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


namespace FreeBook
variable {a t : ℕ}

structure Case (n : ℕ) (k : Fin 3) (a t : ℕ) where
  H : Ticket → Prop
  A : Family n
  f : FrameOf
  target : Exposed k a H
  prior : ∀ i,Exposed k t (A i)
  time : t ≤ 40

variable (d : Case n k a t)
def request (x : Ticket) (b : Bucket n) := d.H x ∧ history d.A b ∧ Event.regular k b x
def stampAt (x : Ticket) (b : Bucket n) (c : Chart n k a t 40) :=
  c.row d.f 0 a x b ∧
  (c.S.Nonempty ∧
    (Coins.Forty.on40 n k).good x b c.S) ∧
  c.H=(fun z => d.H z ∧ z.2=x.2) ∧
  c.A=(fun i z => d.A i z ∧ (i∈c.S → z.2=(b i).2)) ∧
  c.D=(fun _ => none) ∧ c.bs=readBits x 40 6 ∧
  (∀ i∈c.S,firstContact k 40 x (b i) (c.v i)) ∧ ∀ i∉c.S,c.v i=⟨0,0,[]⟩

theorem emit (x : Ticket) (b : Bucket n) (u : request d x b) :
    ∃ c,stampAt d x b c := by
  obtain ⟨S,ne,m⟩ := (Coins.Forty.on40 n k).existsGood x b u.2.2
  have pick (i : Fin n) : ∃ w,i∈S → firstContact k 40 x (b i) w := by
    by_cases h : i∈S
    · obtain ⟨_,c⟩ := read (by decide : 40 ≤ 44) ((Coins.Forty.on40 n k).seen x b S m i h)
      obtain ⟨w,g⟩ := chooseFirst c
      exact ⟨w,fun _ => g⟩
    exact ⟨⟨0,0,[]⟩,fun p => False.elim (h p)⟩
  choose w g using pick
  let c : Chart n k a t 40 := {
    H := fun z => d.H z ∧ z.2=x.2
    A := fun i z => d.A i z ∧ (i∈S → z.2=(b i).2)
    D := fun _ => none
    S := S
    v := fun i => if i∈S then w i else ⟨0,0,[]⟩
    bs := readBits x 40 6
    someRole := ne
    valid := fun i h => by simpa only [if_pos h] using (g i h).1.1
    vis := fun i => (d.prior i).both (exposedRank k _ (fun _ u => i∈S → u=(b i).2))
    clock := fun _ => by change t+0 ≤ 46;have := d.time;omega
    early := fun _ => by change 0 ≤ 11;decide
    target := d.target.both (exposedRank k _ (fun _ u => u=x.2))
    len := by rw [(readBitsOk _ _ _).1] }
  refine ⟨c,?_,⟨ne,m⟩,rfl,rfl,rfl,rfl,?_,?_⟩
  · refine ⟨⟨⟨⟨u.1,rfl⟩,fun i h q => by omega⟩,(readBitsOk x 40 6).2⟩,?_,?_⟩
    · exact fun i => ⟨⟨u.2.1 i,fun _ => rfl⟩,fun _ h => by cases h⟩
    intro i h
    change i∈S at h
    simpa only [c,if_pos h] using (g i h).1.2
  · intro i h
    change i∈S at h
    simpa only [c,if_pos h] using g i h
  intro i h
  exact if_neg h

def book := (BatchPlan.compact (request d) (stampAt d) (emit d)).choose
theorem listing (c : Chart n k a t 40) (h : c∈book d) :
    ∃ x b,request d x b ∧ stampAt d x b c :=
  (BatchPlan.compact (request d) (stampAt d) (emit d)).choose_spec.2 c h
#print axioms listing
end FreeBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

