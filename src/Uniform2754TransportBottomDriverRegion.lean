import Uniform2754TransportBottomDriverAdapt
namespace Uniform2754.Compiler.Tape
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (d : Tape (Q-2)) (U : Table)

def Win (U : Table) (pk : PublicKey) : Prop :=
  let H := oracle U
  let result := execute H z.tp (count (after z.pg sk z.adv) 0) 0
  Consistent H U ∧ evalWithAnswerFn H (z.pg .keygen sk) = some pk ∧
    3 ≤ calls H (z.pg .keygen sk) ∧ (∀ msg, 1 ≤ calls H (z.pg .sign (sk,msg))) ∧
    (result.1 = true ∧ result.2 ≤ Q)

def External : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  let serv := install w a u draw (taped c.1 (gate w) d)
  ∀ i : Fin (Q-2), real z.pg sk (oracle U) serv t i.val =
    walk w a u draw c.1 t (gate w) d i.val →
    Other w a u draw (oracle U) c.1 z.pg sk t (walk w a u draw c.1 t (gate w) d i.val)

def Returned : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  (walk w a u draw c.1 t (gate w) d (Q-2)).1 =
    (.done true,(Raw.eval (oracle U) z.pg sk t).2.2.reverse)

def Joined : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  AgreesOff w T U a u ∧ Installed w a u (physicalDraw w a u T) c.1 t d U

theorem replay (j : z.Joined Q T out h d U) (ok : z.External Q sk oracle T out h d U)
    (win : z.Win Q sk oracle U (z.cfg T out h).2) :
    z.Returned Q sk oracle T out h d U ∨ 1 ≤ z.guesses d T := by
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let draw := physicalDraw w a u T
  let serv := install w a u draw (taped c.1 (gate w) d)
  obtain ⟨consistent,kg,floor,low,passed⟩ := win
  have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
  have ret : Retained w a u T draw := fun _ _ _ => rfl
  have tr := transfer w a u (original (w.build a u)) z.pg sk (oracle U) serv z.tp z.adv c.2
    kg floor low Q passed (by
      intro _ i same
      rw [same]
      exact correct w a u T U draw (oracle U) c.1 z.pg sk t d j.1 ht ret consistent j.2 i (ok i same))
  rcases tr with good|⟨i,clash⟩
  · exact Or.inl good
  right
  rw [z.guess_eq d T out h]
  exact Action.single w (w.build a u).excluded (dummy z.m) (z.tests d T out h draw) _ i
    (Action.clash_hit w (dummy z.m) _ a u _ (admitted _) clash)

end Config
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {K A : Type} {sz : Sizes} {n : ℕ} (w : Layout K) (a : K → Accepted)
    (u : Setup K A) (T : Table) (p : Service sz (K × Coord)) (t : Raw sz Bool) (d : Tape n)
    (q : Query) (v : BitVec 256)

def Produced : Prop :=
  let x := original (w.build a u)
  let draw := physicalDraw w a u T
  ∃ i : Fin n, ∃ o : Layout.Output K, pin a o = o ∧
    let r := (walk w a u draw p t (gate w) d i.val).2
    w.Recognized a u r (PublicRun.visible x r) (addr q) o

theorem authentic (ht : w.FromTable a u T)
    (ev : Event.read q v ∈ (walk w a u (physicalDraw w a u T) p t (gate w) d n).1.2)
    (region : selectedRegion w q) (hit : protectedHit w a q v.toFin) :
    Produced w a u T p t d q ∨ survival w a u (physicalDraw w a u T) p t (gate w) d n = 0 := by
  let x := original (w.build a u)
  let draw := physicalDraw w a u T
  let service := install w a u draw (taped p (gate w) d)
  obtain ⟨i,hi,k,es,r,he,fresh,ans⟩ := first_answer service t x q v n ev
  have hr : Forward r := by
    have same := released w a u draw (taped p (gate w) d) t x i
    change (walk w a u draw p t (gate w) d i).2 =
      publicSet (taped p (gate w) d).grant (walk w a u draw p t (gate w) d i).1.2 at same
    change walk w a u draw p t (gate w) d i = ((.ask q k,es),r) at he
    rw [he] at same
    exact (show r = publicSet p.grant es from same).symm ▸ public_forward p.grant es
  rw [←ans] at hit
  have ret : Retained w a u T draw := fun _ _ _ => rfl
  rcases output_step w a u T draw q r ret hr ht
      ((taped p (gate w) d).answer es q (PublicRun.visible x r)).toFin hit with paid|known
  · right
    have lc := current service t x i
    rw [he] at lc
    have len : es.length = i := lc.2 trivial
    have charge : strike w a u draw p t (gate w) d ⟨i,hi⟩ := by
      refine ⟨q,?_,?_⟩
      · change observation w a u (gate w) ((service.machine t).run x i) = some q
        rw [he]
        simp [observation,fresh,gate,region]
      simpa [taped,len,gate,hi,region] using paid
    unfold survival flag
    exact if_neg (fun h => h ⟨i,hi⟩ hi charge)
  left
  obtain ⟨o,hpin,hrec⟩ := known
  refine ⟨⟨i,hi⟩,o,hpin,?_⟩
  change w.Recognized a u ((service.machine t).run x i).2
    (PublicRun.visible x ((service.machine t).run x i).2) (addr q) o
  rw [he]
  exact hrec
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (d : Tape (Q-2)) (U : Table)

def Faithful : Prop :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  ∀ q v, Event.read q v ∈ (Raw.eval (oracle U) z.pg sk t).2.2.reverse →
    selectedRegion w q → protectedHit w a q v.toFin → Produced w a u T c.1 t d q

theorem exhaustive (j : z.Joined Q T out h d U)
    (win : z.Win Q sk oracle U (z.cfg T out h).2) :
    ¬z.External Q sk oracle T out h d U ∨
    1 ≤ z.guesses d T ∨ z.outputs d T = 1 ∨
      (z.Returned Q sk oracle T out h d U ∧ z.Faithful Q sk oracle T out h d U) := by
  by_cases ok : z.External Q sk oracle T out h d U
  · right
    rcases z.replay Q sk oracle T out h d U j ok win with done|charged
    · right
      by_cases hit : z.outputs d T = 1
      · exact Or.inl hit
      refine Or.inr ⟨done,?_⟩
      unfold Faithful
      intro w a u c t q v mem region target
      have ht : w.FromTable a u T := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
      have seen : Event.read q v ∈
          (walk w a u (physicalDraw w a u T) c.1 t (gate w) d (Q-2)).1.2 := by
        change (walk w a u (physicalDraw w a u T) c.1 t (gate w) d (Q-2)).1 =
          (.done true,(Raw.eval (oracle U) z.pg sk t).2.2.reverse) at done
        rw [done]
        exact mem
      rcases authentic w a u T c.1 t d q v ht seen region target with genuine|marked
      · exact genuine
      apply (hit _).elim
      rw [outputs,z.get_eq T out h]
      exact (congrArg (fun x : ℚ => 1 - x) marked).trans (sub_zero _)
    exact Or.inl charged
  exact Or.inl ok

def Remaining (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ) : Prop :=
  ∀ T out (h : z.actual T z.fuel out) d U, z.Joined Q T out h d U →
    0 ≤ rest T d ∧
    (0 < reward U →
      reward U ≤ 1 ∧ z.Win Q sk oracle U (z.cfg T out h).2 ∧
      ((¬z.External Q sk oracle T out h d U ∨ z.outputs d T = 1 ∨
        (z.Returned Q sk oracle T out h d U ∧ z.Faithful Q sk oracle T out h d U)) →
         reward U ≤ rest T d))

theorem account (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ)
    (other : z.Remaining Q sk oracle reward rest) :
    (∑ T ∈ z.good, ∑ _d : Tape (Q-2), reward T) ≤
      ∑ T ∈ z.good, ∑ d, (z.expense d T + rest T d) := by
  refine le_trans (z.coupling (Q-2) reward (fun U b => z.guesses b U + rest U b) ?_) ?_
  · intro R y g b V w a u c t safe copied
    have j : z.Joined Q R y g b V := ⟨safe,copied⟩
    obtain ⟨pos,case⟩ := other R y g b V j
    have nn : 0 ≤ z.guesses b R := by
      rw [z.guess_eq b R y g]
      exact Action.positive _ _ _ _ _
    by_cases won : 0 < reward V
    · obtain ⟨one,win,paid⟩ := case won
      have ext := z.exhaustive Q sk oracle R y g b V j win
      rcases ext with e|charge|e
      · exact (paid (.inl e)).trans (le_add_of_nonneg_left nn)
      · exact (one.trans charge).trans (le_add_of_nonneg_right pos)
      exact (paid (.inr e)).trans (le_add_of_nonneg_left nn)
    exact (le_of_not_gt won).trans (add_nonneg nn pos)
  · rw [sum_comm,sum_comm (s:=z.good)]
    refine sum_le_sum ?_
    intro b _
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add (z.adapt b) le_rfl

end Config
end
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
namespace Config
open Short2755.Primary.RootGame.Alias29.External.Stopped
variable (z : Config) (Q : ℕ) (sk : SecretKey) (oracle : Table → Hash)
    (reward : Table → ℚ) (rest : Table → Tape (Q-2) → ℚ)

def price : ℚ :=
  ∑ T ∈ z.good, (fair (Q-2)).ev (fun d => z.expense d T + rest T d)

theorem covered (other : z.Remaining Q sk oracle reward rest) :
    (∑ T ∈ z.good, reward T) ≤ z.price Q rest := by
  have ev := z.account Q sk oracle reward rest other
  let R : ℚ := Fintype.card (Tape (Q-2))
  have pos : 0 < R := Nat.cast_pos.mpr Fintype.card_pos
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at ev
  unfold price
  simp only [fair_ev,←sum_div]
  rw [le_div_iff₀ pos,mul_comm]
  exact ev

def extra (n : ℕ) (f : Table → Tape n → ℚ) : ℚ :=
  ∑ T ∈ z.good, (fair n).ev (fun d => f T d - z.outputs d T)

theorem actual_budget (x : ℚ) (hx : Menu.c ≤ x) (lo : Short2755.Windows.floorQ ≤ x) (hi : x ≤ 1) :
    z.price Q rest ≤ cost x (Q-2) * z.good.card + z.extra (Q-2) rest := by
  have h (T) (ht : T ∈ z.good) :
      (fair (Q-2)).ev (fun d => z.expense d T + z.outputs d T) ≤ cost x (Q-2) := by
    simp only [good,successes,mem_filter,mem_univ,true_and] at ht
    obtain ⟨out,g⟩ := ht
    simp only [expense,outputs,z.get_eq T out g]
    let w := z.layout
    let a := z.menus T out g
    let u := z.study T out g
    let c := z.cfg T out g
    exact budget w a u (physicalDraw w a u T) c.1 (compile z.pg z.adv z.tp c.2)
      (gate w) (Q-2) x hx lo hi
  have bound := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_comm] at bound
  refine le_trans ?_ (add_le_add bound (le_refl (z.extra (Q-2) rest)))
  rw [extra,←sum_add_distrib]
  apply sum_le_sum
  intro T _
  rw [←Short2755.Primary.RootGame.add]
  apply Short2755.Primary.RootGame.mono
  intro d
  rw [add_assoc,add_sub_cancel]

end Config
end
noncomputable section
open ShrincsGolf
open Uniform2754.Menu (Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {K : Type} (w : Layout K) (E : K × Coord → Finset Label) (r : K × Coord → Bool)

theorem candidate_port (f : Field) (x : Label) (h : (w.candidate E r f x).isSome) :
    ∃ p, w.field p = f := by
  by_contra miss
  have he : w.operandIndex f = none := by simp [operandIndex,Function.extend,miss]
  simp [candidate,he] at h

theorem pair_target {p i b} (x y : Label) (h : ∃ t, w.field t = .child p i b) :
    ∃ o, middle o ∧ place (.half p i x y) = place (w.read o) := by
  obtain ⟨t,h⟩ := h
  cases t <;> simp [field] at h
  rename_i k z c
  exact ⟨.pair k z (0,0),trivial,by rw [←h.1,←h.2.1]; rfl⟩

theorem points (t : Read Label) (h : (w.classify E r t).isSome) :
    ∃ o, middle o ∧ place t = place (w.read o) := by
  cases t with
  | unary p j i d x =>
    obtain ⟨f,eq⟩ := candidate_port w E r (.step p j i d) x h
    cases f <;> simp [field] at eq
    · rename_i k b c e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact ⟨.q k b c e 0,trivial,rfl⟩
    · rename_i k b e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
      exact ⟨.h k b e (0,0),trivial,rfl⟩
  | half p i x y =>
    rw [classify] at h
    cases e : w.candidate E r (.child p i false) x with
    | none =>
      rw [e] at h
      exact pair_target w x y (candidate_port w E r (.child p i true) y h)
    | some z =>
      exact pair_target w x y (candidate_port w E r (.child p i false) x (by simp [e]))
  | _ => contradiction

theorem region (q : Query) (h : (w.firstOperand E r (addr q)).isSome) : selectedRegion w q := by
  unfold firstOperand RequestView.parse at h
  split at h
  · rename_i e
    obtain ⟨o,mid,p⟩ := points w E r _ h
    obtain ⟨b,v,t,eq,he⟩ := e.choose_spec
    rw [he] at p
    exact ⟨o,mid,b,v,t,eq,by cases t <;> exact p⟩
  contradiction

theorem silent : ¬(w.firstOperand E r (2^512)).isSome := by
  unfold firstOperand RequestView.parse
  split
  · rename_i e
    obtain ⟨t,b,v,y,eq,_⟩ := e
    have lt : packet b v y < 2^512 := by
      cases y <;> first | exact Calls.Wire.Ring.bound _ | exact Calls.Wire.Root.bound _
    exact (lt_irrefl _ (eq.symm ▸ lt)).elim
  simp [classify]
end
end Uniform2754.Compiler.Tape
