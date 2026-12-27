import MorseLean.ResidueValues
noncomputable section
open IsLocalRing
namespace OddBernoulli.Tower
variable {R : Type*} [CommRing R] {k : ℕ}

theorem binary (x y : R) (k : ℕ) : 2 ∣ (x+y)^(2^k)-x^(2^k)-y^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih
    rw [pow_succ,pow_mul,pow_mul,pow_mul]
    rw [show (x+y)^(2^k) = x^(2^k)+y^(2^k)+2*r by linear_combination hr]
    exact ⟨x^(2^k)*y^(2^k)+2*r*(x^(2^k)+y^(2^k)+r),by ring⟩

def step (k : ℕ) (B : Subring R) : Subring R where
  carrier := {x | x ∈ B ∧ ∃ y ∈ B, x^(2^(k+1))-x=2*y}
  zero_mem' := ⟨B.zero_mem,0,B.zero_mem,by simp⟩
  one_mem' := ⟨B.one_mem,0,B.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,a,ha,e⟩ ⟨hy,b,hb,g⟩
    obtain ⟨z,hz⟩ := binary (⟨x,hx⟩ : B) ⟨y,hy⟩ (k+1)
    have h := congrArg B.subtype hz
    simp only [map_sub,map_add,map_pow,map_mul,map_ofNat] at h
    refine ⟨B.add_mem hx hy,(z:R)+a+b,B.add_mem (B.add_mem z.property ha) hb,?_⟩
    change (x+y)^(2^(k+1))-x^(2^(k+1))-y^(2^(k+1))=2*(z:R) at h
    linear_combination h+e+g
  neg_mem' := by
    rintro x ⟨hx,a,ha,e⟩
    refine ⟨B.neg_mem hx,x+a,B.add_mem hx ha,?_⟩
    rw [(even_power (by omega : 1 ≤ k+1)).neg_pow]
    linear_combination e
  mul_mem' := by
    rintro x y ⟨hx,a,ha,e⟩ ⟨hy,b,hb,g⟩
    refine ⟨B.mul_mem hx hy,a*y^(2^(k+1))+x*b,
      B.add_mem (B.mul_mem ha (B.pow_mem hy _)) (B.mul_mem hx hb),?_⟩
    rw [mul_pow]
    linear_combination y^(2^(k+1))*e+x*g

def level (R : Type*) [CommRing R] (k : ℕ) : ℕ → Subring R
  | 0 => ⊤
  | n+1 => step k (level R k n)

def core (R : Type*) [CommRing R] (k : ℕ) : Subring R where
  carrier := {x | ∀ n, x ∈ level R k n}
  zero_mem' := fun n => (level R k n).zero_mem
  one_mem' := fun n => (level R k n).one_mem
  add_mem' := fun hx hy n => (level R k n).add_mem (hx n) (hy n)
  mul_mem' := fun hx hy n => (level R k n).mul_mem (hx n) (hy n)
  neg_mem' := fun hx n => (level R k n).neg_mem (hx n)

theorem next {x : R} {n : ℕ} : x ∈ level R k (n+1) ↔
    x ∈ level R k n ∧ ∃ y ∈ level R k n, x^(2^(k+1))-x=2*y := Iff.rfl

theorem cancel_unit {x y : R} (hu : IsUnit x) (n : ℕ) (hx : x ∈ level R k n)
    (h : x*y ∈ level R k n) : y ∈ level R k n := by
  induction n generalizing x y with
  | zero => exact Subring.mem_top _
  | succ n ih =>
    obtain ⟨hx,a,ha,ea⟩ := next.mp hx
    obtain ⟨h,b,hb,eb⟩ := next.mp h
    have hy := ih hu hx h
    let q := 2^(k+1)
    obtain ⟨z,hz⟩ := hu.dvd (a:=b-a*y^q)
    have hm := ih hu hx (hz ▸ (level R k n).sub_mem hb
      ((level R k n).mul_mem ha ((level R k n).pow_mem hy q)) : x*z ∈ level R k n)
    refine next.mpr ⟨hy,z,hm,hu.mul_left_cancel ?_⟩
    rw [mul_pow] at eb
    unfold q at hz
    linear_combination eb - y^(2^(k+1))*ea + 2*hz

theorem lift_even {x : R} {n : ℕ} (hx : x ∈ level R k n)
    (h : ∃ y ∈ level R k n, x=2*y) : x ∈ level R k (n+1) := by
  obtain ⟨y,hy,rfl⟩ := h
  let q := 2^(k+1)-1
  refine next.mpr ⟨hx,y*((2*y)^q-1),(level R k n).mul_mem hy
    ((level R k n).sub_mem ((level R k n).pow_mem hx _) (level R k n).one_mem),?_⟩
  have e : 2^(k+1)=q+1 := by unfold q; have := Nat.two_pow_pos (k+1); omega
  rw [e,pow_succ]; ring
end OddBernoulli.Tower
