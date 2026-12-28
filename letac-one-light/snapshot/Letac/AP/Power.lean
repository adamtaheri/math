module
public import Letac.AP.Raw
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section
noncomputable section
namespace Letac.AP
open Finset

def P (a : ℝ) (n : ℕ) (x : ℝ) := ∃ f : ℕ → ℤ, x = ∑ i ∈ range n, f i * a^i
namespace P
variable {a x y : ℝ} {n m : ℕ}

theorem nil (h : P a 0 x) : x = 0 := by
  obtain ⟨f,h⟩ := h
  simpa using h

theorem zero : P a n 0 := ⟨fun _ => 0, by simp⟩

theorem add (h : P a n x) (g : P a n y) : P a n (x+y) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  exact ⟨fun i => f i + k i, by simp [add_mul,sum_add_distrib]⟩

theorem sub (h : P a n x) (g : P a n y) : P a n (x-y) := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  exact ⟨fun i => f i - k i, by simp [sub_mul,sum_sub_distrib]⟩

theorem mul (h : P a n x) (z : ℤ) : P a n (z*x) := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨fun i => z*f i, by simp [mul_assoc,mul_sum]⟩

theorem power (h : m < n) : P a n (a^m) := by
  exact ⟨fun i => if m=i then 1 else 0, by simp [ite_mul,h]⟩

theorem one (h : 0 < n) : P a n 1 := by simpa using (power (a:=a) h)

theorem sum {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, P a n (f i)) : P a n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (a:=a) (n:=n))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem mono (h : P a n x) (h' : n ≤ m) : P a m x := by
  obtain ⟨f,rfl⟩ := h
  exact sum fun i hi => (power ((mem_range.mp hi).trans_le h')).mul _

theorem split (h : P a (n+1) x) : ∃ y : ℝ, P a n y ∧ ∃ z : ℤ, x = y+z*a^n := by
  obtain ⟨f,rfl⟩ := h
  exact ⟨_,⟨f,rfl⟩,f n,sum_range_succ ..⟩

theorem next (h : P a n x) : P a (n+1) (a*x) := by
  obtain ⟨f,rfl⟩ := h
  rw [mul_sum]
  apply sum
  intro i hi
  rw [mul_left_comm, ←pow_succ']
  exact (power (Nat.succ_lt_succ (mem_range.mp hi))).mul _

theorem reduce (h : P a n (a^n)) (g : P a n x) : P a n (a*x) := by
  obtain ⟨y,hy,z,hz⟩ := g.next.split
  exact hz.symm ▸ hy.add (h.mul z)

theorem independent (h : ∀ j < n, ∀ c : ℤ, P a j (c*a^j) → c = 0)
    (f : ℕ → ℤ) (hf : ∑ i ∈ range n, f i * a^i = (0:ℝ)) :
    ∀ i < n, f i = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [sum_range_succ] at hf
    have hz : f k = 0 := h k (by omega) _ (by
      exact ⟨fun i => -f i, by simp [sum_neg_distrib]; linarith⟩)
    simp only [hz,Int.cast_zero,zero_mul,add_zero] at hf
    intro i hi
    rcases (show i ≤ k by omega).eq_or_lt with hh|hh
    · rwa [hh]
    · exact ih (fun j hj => h j (by omega)) hf i hh

private theorem clear {a : ℝ} {d N : ℕ} (c : ℤ) (h : P a d (c*a^d))
    (hd : 0 < d) : ∀ x, P a N x → P a d ((c:ℝ)^N*x) := by
  have step (x : ℝ) (hx : P a d x) : P a d ((c:ℝ)*(a*x)) := by
    obtain ⟨y,hy,z,hz⟩ := hx.next.split
    rw [hz,mul_add,mul_left_comm (c:ℝ) (z:ℝ)]
    exact (hy.mul _).add (h.mul _)
  induction N with
  | zero =>
    intro x hx
    rw [hx.nil,mul_zero]; exact zero
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,z,rfl⟩ := hx.split
    have hh : P a d ((c:ℝ)^n*a^n) := by
      clear ih hy hx
      induction n with
      | zero => simpa using (one (a:=a) hd)
      | succ k ih =>
        rw [pow_succ',pow_succ' a,mul_mul_mul_comm,mul_assoc]
        exact step _ ih
    rw [mul_add,pow_succ',mul_assoc,mul_assoc]
    apply add
    · exact (ih _ hy).mul _
    · rw [mul_left_comm ((c:ℝ)^n)]
      exact (hh.mul _).mul _


private def Mod (a : ℝ) (h N p : ℕ) (x : ℝ) :=
  ∃ y z, P a h y ∧ P a N z ∧ x = y+p*z

private theorem modAll {h N p : ℕ} (g : P a N (a^N)) (_h0 : h ≤ N)
    (h1 : Mod a h N p (a^h)) (x : ℝ) (hx : P a N x) : Mod a h N p x := by
  have under (x : ℝ) (hx : P a h x) : Mod a h N p x := ⟨x,0,hx,zero,by simp⟩
  have plus {x y : ℝ} (hx : Mod a h N p x) (hy : Mod a h N p y) : Mod a h N p (x+y) := by
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    obtain ⟨w,z,hw,hz,rfl⟩ := hy
    exact ⟨u+w,v+z,hu.add hw,hv.add hz,by ring⟩
  have scale {x : ℝ} (hx : Mod a h N p x) (z : ℤ) : Mod a h N p (z*x) := by
    obtain ⟨u,v,hu,hv,rfl⟩ := hx
    exact ⟨z*u,z*v,hu.mul _,hv.mul _,by ring⟩
  have powers (n : ℕ) : Mod a h N p (a^n) := by
    induction n with
    | zero =>
      rcases Nat.eq_zero_or_pos h with he | he
      · subst h
        exact h1
      · exact under _ (power he)
    | succ n ih =>
      obtain ⟨y,z,hy,hz,he⟩ := ih
      obtain ⟨u,hu,c,hc⟩ := hy.next.split
      rw [pow_succ',he,mul_add,hc,mul_left_comm a (p:ℝ)]
      exact plus (plus (under _ hu) (scale h1 c)) ⟨0,a*z,zero,reduce g hz,by ring⟩
  suffices ∀ m, ∀ x, P a m x → Mod a h N p x from this N x hx
  clear hx x
  intro m x hx
  induction m using Nat.rec generalizing x with
  | zero => rw [hx.nil]; exact under _ zero
  | succ n ih =>
    obtain ⟨y,hy,c,rfl⟩ := hx.split
    exact plus (ih y hy) (scale (powers n) c)

private theorem smallRel {p N : ℕ} (hp : p.Prime) (h : n ≤ N)
    (hx : P a n x) (hy : P a N y) (he : x = p*y) :
    P a n y ∨ ∃ k < n, Mod a k N p (a^k) := by
  have h0 := hp.pos
  have hp0 : (0:ℝ) < p := by positivity
  induction n generalizing x y with
  | zero =>
    have h' : y = 0 := (mul_eq_zero.mp (he.symm.trans hx.nil)).resolve_left hp0.ne'
    rw [h']; exact Or.inl zero
  | succ n ih =>
    obtain ⟨u,hu,c,rfl⟩ := hx.split
    by_cases hd : (p:ℤ) ∣ c
    · obtain ⟨z,rfl⟩ := hd
      push_cast at he
      have hy' := hy.sub ((power (show n < N by omega)).mul z)
      rcases ih (by omega) hu hy' (by linarith) with hh|⟨k,hk,hh⟩
      · left
        have h' := (hh.mono (Nat.le_succ n)).add ((power (show n < n+1 by omega)).mul z)
        simpa using h'
      · exact Or.inr ⟨k,by omega,hh⟩
    · have hc : Int.gcd p c = 1 := by
        rw [Int.gcd,Int.natAbs_natCast]
        exact hp.coprime_iff_not_dvd.mpr (by
          intro hh
          exact hd (Int.dvd_natAbs.mp (by exact_mod_cast hh)))
      have hz := Int.gcd_eq_gcd_ab p c
      rw [hc] at hz
      let A := Int.gcdA p c
      let B := Int.gcdB p c
      have hz' : (1:ℝ) = p*A+c*B := by exact_mod_cast hz
      right
      refine ⟨n,by omega,-B*u,A*a^n+B*y,?_,?_,?_⟩
      · simpa only [Int.cast_neg] using hu.mul (-B)
      · exact ((power (show n < N by omega)).mul _).add (hy.mul _)
      · linarith only [congrArg (fun w : ℝ => w*a^n) hz',congrArg (fun w : ℝ => w*B) he]


theorem minimal {N : ℕ} (hN : P a N (a^N)) :
    ∃ d, 0 < d ∧ P a d (a^d) ∧ (∀ j < d, ∀ c : ℤ, P a j (c*a^j) → c = 0) := by
  classical
  let Rel (d k : ℕ) := 0 < k ∧ P a d (k*a^d)
  have ex : ∃ d, ∃ k, Rel d k := ⟨N,1,by decide,by simpa using hN⟩
  let d := Nat.find ex
  have hd : ∃ k, Rel d k := Nat.find_spec ex
  let k := Nat.find hd
  obtain ⟨hk,hk'⟩ : Rel d k := Nat.find_spec hd
  have hd0 : 0 < d := by
    by_contra h
    rw [show d=0 by omega] at hk'
    have := hk'.nil
    simp at this
    omega
  have hmin : ∀ j < d, ∀ c : ℤ, P a j (c*a^j) → c = 0 := by
    intro j hj c hc
    by_contra hh
    apply Nat.find_min ex hj
    refine ⟨c.natAbs,by omega,?_⟩
    rcases le_or_gt 0 c with h | h
    · rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
      exact hc
    · rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_neg h]
      simpa using hc.mul (-1)
  refine ⟨d,hd0,?_,hmin⟩
  by_cases he : k = 1
  · simpa [he] using hk'
  obtain ⟨p,hp,z,hz⟩ := Nat.exists_prime_and_dvd he
  have hpp := hp.one_lt
  have hdN : d ≤ N := Nat.find_min' ex ⟨1,by decide,by simpa using hN⟩
  have hz0 : 0 < z := Nat.pos_of_ne_zero (by intro h; simp [h] at hz;omega)
  have hh : P a N (a^d) := by
    rcases hdN.eq_or_lt with e|e
    · rw [e]; exact hN
    · exact power e
  have hclear : P a N (z*a^d) := by simpa using hh.mul z
  rcases smallRel hp hdN hk' hclear (by rw [hz]; push_cast;ring) with h|⟨j,hj,h⟩
  · have hl : z < k := by nlinarith
    exact (Nat.find_min hd hl ⟨hz0,h⟩).elim
  let D : ℕ := k^N
  have hD : 0 < D := pow_pos hk _
  have approx (n : ℕ) : ∃ x y, P a j x ∧ P a N y ∧ a^j = x+(p:ℝ)^n*y := by
    induction n with
    | zero => exact ⟨0,a^j,zero,power (hj.trans_le hdN),by ring⟩
    | succ n ih =>
      obtain ⟨x,y,hx,hy,he⟩ := ih
      obtain ⟨u,v,hu,hv,hv'⟩ := modAll hN (hj.le.trans hdN) h _ hy
      refine ⟨x+(p:ℝ)^n*u,v,hx.add ?_,hv,?_⟩
      · simpa using hu.mul ((p:ℤ)^n)
      · rw [he,hv'];ring
  obtain ⟨x,y,hx,hy,hxy⟩ := approx D
  have hy' : P a d (D*y) := by
    simpa [D] using clear (k:ℤ) (by simpa using hk') hd0 _ hy
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy'
  let T (i : ℕ) : ℤ := (if i=j then (D:ℤ) else 0) -
      (if i<j then D*f i else 0) - (p:ℤ)^D*g i
  have hzsum : ∑ i ∈ range d, T i*a^i = (0:ℝ) := by
    have hsum : ∑ i ∈ range d, (if i<j then (D:ℝ)*f i else 0)*a^i = D*x := by
      rw [hf,mul_sum,← sum_subset (range_mono hj.le) (f:=fun i : ℕ =>
        (if i<j then (D:ℝ)*f i else 0)*a^i) (by
          intro i hi hn; rw [mem_range] at hn; simp [hn])]
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi,mul_assoc]
    simp only [T,Int.cast_sub,apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero,
      Int.cast_natCast,Int.cast_mul,Int.cast_pow,sub_mul,sum_sub_distrib,hsum]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,hj,ite_true,mul_assoc,←mul_sum,←hg]
    rw [hxy]
    ring
  have hT := independent hmin T hzsum j hj
  simp only [T,ite_true,lt_self_iff_false,ite_false,sub_zero] at hT
  have dvd : p^D ∣ D := by
    have hx : ((p^D:ℕ):ℤ) ∣ (D:ℤ) := ⟨g j,by push_cast;omega⟩
    exact_mod_cast hx
  have hh := Nat.le_of_dvd hD dvd
  have hle := Nat.pow_le_pow_left hpp D
  have hlt : D < 2^D := Nat.lt_two_pow_self
  exact (hlt.not_ge (hle.trans hh)).elim

end P
end Letac.AP
