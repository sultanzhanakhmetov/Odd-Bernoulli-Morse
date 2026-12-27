import MorseLean.LemmaThree
noncomputable section
open IsLocalRing
namespace OddBernoulli.Quad
open Tower Digit
variable {A : ValuationSubring ℂ} {k : ℕ} {g u v : A}

structure Pair (A : ValuationSubring ℂ) (k : ℕ) (g : A) where
  other : A
  different : g ≠ other
  alg : IsAlgebraic ℚ (A.subtype g)
  alg' : IsAlgebraic ℚ (A.subtype other)
  sum : g + other ∈ core A k
  prod : g * other ∈ core A k

theorem Pair.force (hA : ¬ IsUnit (2:A)) (P Q : Pair A k g)
    (h : g+P.other ≠ g+Q.other) : g ∈ core A k := by
  have ne : P.other-Q.other ≠ 0 := sub_ne_zero.mpr fun e => h (by rw [e])
  obtain ⟨e,he⟩ := alg_factor hA ne (by rw [map_sub];exact P.alg'.sub Q.alg')
  apply sat hA _ _ e he
  · rw [show P.other-Q.other=(g+P.other)-(g+Q.other) by ring]
    exact (core A k).sub_mem P.sum Q.sum
  · rw [show (P.other-Q.other)*g=g*P.other-g*Q.other by ring]
    exact (core A k).sub_mem P.prod Q.prod

theorem affine (c : Scale A) (hc : ∀ j, A.subtype (c.c j) = (d j : ℂ))
    (hA : ¬ IsUnit (2:A)) {x : A} (hm : x ∈ core A k)
    (hs : u+v ∈ core A k) (hp : u*v ∈ core A k) (n : ℕ) :
    ∃ L ∈ core A k, ∃ M ∈ core A k, c.F (x+u) 1 n=L+M*u ∧ c.F (x+v) 1 n=L+M*v := by
  have hg := jet_mem hA hc hm n
  have hl := lin_mem (core A k) hg hs hp
  refine ⟨_,(core A k).sub_mem (hg 0) ((core A k).mul_mem hp (hl n 1)),_,hl (n+1) 0,?_,?_⟩
  · rw [← jet_sum c hc,horner0 _ u v]
  · rw [← jet_sum c hc,horner0 _ v u,add_comm v u,mul_comm v u]

theorem pair_exists (hA : ¬ IsUnit (2:A)) {z : A}
    (hs : u+v ∈ core A k) (hp : u*v ∈ core A k)
    (af : ∃ L ∈ core A k, ∃ M ∈ core A k, g=L+M*u ∧ z=L+M*v)
    (ne : g≠z) (ag : IsAlgebraic ℚ (A.subtype g)) (az : IsAlgebraic ℚ (A.subtype z)) :
    ∃ P : Pair A k g, P.other=z ∧ (g ∈ core A k → u ∈ core A k) := by
  obtain ⟨L,hl,M,hm,a,b⟩ := af
  let R := core A k
  refine ⟨⟨z,ne,ag,az,?_,?_⟩,rfl,?_⟩
  · rw [a,b,show L+M*u+(L+M*v)=L+L+M*(u+v) by ring]
    exact R.add_mem (R.add_mem hl hl) (R.mul_mem hm hs)
  · rw [a,b,show (L+M*u)*(L+M*v)=L^2+L*M*(u+v)+M^2*(u*v) by ring]
    exact R.add_mem (R.add_mem (R.pow_mem hl _) (R.mul_mem (R.mul_mem hl hm) hs))
      (R.mul_mem (R.pow_mem hm _) hp)
  · intro hg
    obtain ⟨e,he⟩ := alg_factor hA (sub_ne_zero.mpr ne) (by rw [map_sub];exact ag.sub az)
    have hd : M ∣ g-z := ⟨u-v,by rw [a,b];ring⟩
    apply sat hA hm _ e (hd.trans he)
    rw [show M*u=g-L by rw [a];ring]
    exact R.sub_mem hg hl
end OddBernoulli.Quad
