import MorseLean.Centers
import MorseLean.PairValues
import MorseLean.SplitDigit
import MorseLean.FourMorse
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Tower Digit
variable {A : ValuationSubring ℂ} {k w : ℕ} {c : Scale A}

structure Packet (A : ValuationSubring ℂ) (k w : ℕ) (a g : A) where
  pair : Pair A k g
  x : A
  center_eq : x^(2*w)=(x+1)^(2*w)
  red : residue A x=residue A a
  m : A
  trace_eq : 2*m=g+pair.other
  mean : 4 ∣ m-x^(2*w)*(1+2*x)
  split : g ∈ core A k → 4 ∣ g-x^(2*w)*(1+2*x^2)

set_option maxHeartbeats 900000 in
theorem packet_aux (hA : ¬ IsUnit (2:A)) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (hw : Odd w) (hn : 1 < w) {x u v : A} (hm : x ∈ core A k)
    (hx : x^(2*w)=(x+1)^(2*w)) (hu : residue A u=0) (hv : residue A v=0) (hne : u≠v)
    (ha : (B (2*w)).eval (A.subtype (x+u))=0) (hb : (B (2*w)).eval (A.subtype (x+v))=0) :
    Nonempty (Packet A k w (x+u) (c.F (x+u) 1 (2*w+1))) := by
  have lift (t : A) (h : (B (2*w)).eval (A.subtype t)=0) : c.F t 1 (2*w)=0 := by
    apply Subtype.ext
    change A.subtype _ = 0
    rw [Jets.liftF c hc,h,mul_zero]
  obtain ⟨s,sm,p,pm,hs,hp,hs',hp',h10⟩ :=
    lemma3 hA hc hw hn hm hx hu hv hne (lift _ ha) (lift _ hb)
  let R := core A k
  have ms : u+v ∈ R := by rw [hs,two_mul]; exact R.add_mem sm sm
  have mp : u*v ∈ R := by rw [hp,two_mul]; exact R.add_mem pm pm
  have alg (t : A) (h : (B (2*w)).eval (A.subtype t)=0) :
      IsAlgebraic ℚ (A.subtype (c.F t 1 (2*w+1))) := by
    rw [Jets.liftF c hc]; exact alg_value (by omega : 0<2*w) h _
  have ne : c.F (x+u) 1 (2*w+1) ≠ c.F (x+v) 1 (2*w+1) := by
    intro e
    have h := congrArg A.subtype e
    rw [Jets.liftF c hc,Jets.liftF c hc] at h
    apply Jets.proposition8 hA hw (by decide : 0<1) (x+u) (x+v)
      (by simp [hu,hv]) (fun a => hne (add_left_cancel a))
    · simpa only [pow_one] using ha
    · simpa only [pow_one] using hb
    · simpa only [pow_one] using mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) h
  obtain ⟨P,ep,force⟩ := pair_exists hA ms mp (affine c hc hA hm ms mp (2*w+1)) ne
    (alg _ ha) (alg _ hb)
  obtain ⟨m,em,dm⟩ := mean_of_local_data c hc x u v s p hw hx hs hp hs' hp' h10
  refine ⟨⟨P,x,hx,by simp [hu],m,?_,dm,?_⟩⟩
  · apply Subtype.ext
    change A.subtype (2*m) = A.subtype (c.F (x+u) 1 (2*w+1)+P.other)
    rw [ep,map_add,map_mul,map_ofNat,Jets.liftF c hc,Jets.liftF c hc,em]
  intro hg
  obtain ⟨z,_,ez⟩ := Tower.halve (force hg) hu
  have pd : 2 ∣ p := by
    refine ⟨z*(s-z),mul_left_cancel₀ (by norm_num : (2:A)≠0) ?_⟩
    rw [← hp,show v=2*s-u by linear_combination hs,ez];ring
  have ht : 2 ∣ (x*(x+1))^2+x*(x+1)+1 := by simpa using dvd_sub pd hp'
  have hd : 2 ∣ c.F x 1 (2*w) := by
    obtain ⟨r,hr⟩ := h10
    exact ⟨p*jet c x (2*w) 2+2*r,by linear_combination hr⟩
  have h1 := split_shift c hc (show 2 ∣ u from ⟨z,ez⟩) hd
  have h2 := split_center c hw (by omega : 2 ≤ 2*w) rfl hx ht
  simpa only [sub_add_sub_cancel] using dvd_add h1 h2

theorem packet (hA : ¬ IsUnit (2:A)) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (hw : Odd w) (hn : 1 < w) (hk : w ∣ 2^(k+1)-1) (a : A)
    (ha : (B (2*w)).eval (A.subtype a)=0) :
    Nonempty (Packet A k w a (c.F a 1 (2*w+1))) := by
  obtain ⟨x,rx,ex⟩ := center hA hw a ha
  obtain ⟨b,rb,ne,hb⟩ := companion hA hw a ha
  have eq : x^(2*w)=(x+1)^(2*w) := by rw [Nat.mul_comm,pow_mul,pow_mul,ex]
  have h := packet_aux (u:=a-x) (v:=b-x) hA hc hw hn (center_core x hk ex) eq
    (by simp [rx]) (by simp [rx,rb]) (fun e => ne (by linear_combination -e))
    (by simpa using ha) (by simpa using hb)
  simpa using h
end OddBernoulli.Quad
