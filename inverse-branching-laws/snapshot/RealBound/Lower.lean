import RealBound.ShellEq

/-! # Independent grids and orientations of all guard pairs -/
noncomputable section
namespace «GL».Excess
open Finset
variable {k n : ℕ} {δ : ℝ}

abbrev Key (k n : ℕ) := (Fin k → Fin n × (Fin (n-2) → Bool)) × (Option (Fin k) → Bool)

private theorem pair_sum {s : ℝ} (hs : 3/2 < s) (b : Bool) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2*a*c=1 ∧ a+c=s ∧ (a<c ↔ b = true) := by
  have h : 0 < s^2-2 := by nlinarith
  let z := Real.sqrt (s^2-2)
  have ez : z^2 = s^2-2 := Real.sq_sqrt h.le
  have hz : 0 < z := Real.sqrt_pos.mpr h
  have ht : z < s := by nlinarith
  cases b
  · exact ⟨(s+z)/2,(s-z)/2,by linarith,by linarith,by nlinarith,by ring,
      by simp; linarith⟩
  · exact ⟨(s-z)/2,(s+z)/2,by linarith,by linarith,by nlinarith,by ring,
      by simp; linarith⟩

/-- Normalization fixes the sum of the reference pair once all gaps and
data entries are specified. Every pair has enough room for both orders. -/
private theorem reserve [NeZero k] [NeZero n]
    (t : Fin k → ℝ) (y : DataIx k n → ℝ) (h : ∀ j, t j ≤ 1/2)
    (hy : ∀ p, y p ≤ 2) :
    ∃ s : ℝ, 3/2 < s ∧ s + (∑ j, (s+t j)) + (∑ p, y p)/(100*N k n^2) = Z k n := by
  have h₁ : (∑ j, t j) ≤ (k:ℝ) * (1/2) := by
    simpa using sum_le_sum (s:=univ) (fun j _ => h j)
  have hn : 1 ≤ N k n := by
    unfold N
    exact_mod_cast (show 1 ≤ Fintype.card (DataIx k n) from Fintype.card_pos)
  have hp : 0 < N k n := npos
  have h₂ : (∑ p, y p) ≤ N k n * 2 := by
    simpa only [N,sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun p _ => hy p)
  have h₃ : (∑ p, y p)/(100*N k n^2) ≤ 1/50 :=
    (div_le_iff₀ (by positivity : 0 < 100*N k n^2)).mpr (by nlinarith)
  let s := (Z k n - (∑ j, t j) - (∑ p, y p)/(100*N k n^2)) / ((k:ℝ)+1)
  have hk : 0 < (k:ℝ)+1 := by positivity
  refine ⟨s,(lt_div_iff₀ hk).mpr ?_,?_⟩
  · unfold Z G
    linarith [show 0 < 1/(100*N k n) by positivity]
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : s*((k:ℝ)+1) = Z k n - (∑ j, t j) - (∑ p, y p)/(100*N k n^2) :=
      div_mul_cancel₀ _ hk.ne'
    linarith

private def produce (a b : Option (Fin k) → ℝ) (y : DataIx k n → ℝ) : Vec k n
  | .inl (j,true) => a j
  | .inl (j,false) => b j
  | .inr p => y p

private theorem complete [NeZero k] [NeZero n]
    (t : Fin k → ℝ) (y : DataIx k n → ℝ) (o : Option (Fin k) → Bool)
    (h : ∀ j, 0 ≤ t j ∧ t j ≤ 1/2)
    (hy : ∀ p, 0 < y p ∧ y p ≤ 2)
    (he : ∀ p, (y p-1)^2 = δ*test p.2 (t p.1) 1) :
    ∃ x : Vec k n, Good δ 0 x ∧ (∀ j, left x j < right x j ↔ o j = true) ∧
      (∀ j, gap x j = t j) ∧ entry x = y := by
  obtain ⟨s,hs,hm⟩ := reserve t y (fun j => (h j).2) (fun p => (hy p).2)
  let T : Option (Fin k) → ℝ := fun j => j.elim s (fun i => s+t i)
  have ht (j) : 3/2 < T j := by
    cases j with
    | none => exact hs
    | some i => exact hs.trans_le (le_add_of_nonneg_right (h i).1)
  choose a b hab using fun j => pair_sum (ht j) (o j)
  let x := produce a b y
  have prod (j) : 2*left x j*right x j = 1 := (hab j).2.2.1
  have sums (j) : left x j + right x j = T j := (hab j).2.2.2.1
  have hg (j) : gap x j = t j := by
    rw [gap,sums,sums]
    exact add_sub_cancel_left s (t j)
  refine ⟨x,⟨?_,?_,fun j => by rw [zero_mul,prod,sub_self],
    fun j => by rw [zero_mul,prod,sub_self],?_⟩,fun j => (hab j).2.2.2.2,hg,rfl⟩
  · rintro (⟨j,_|_⟩|p)
    · exact (hab j).2.1
    · exact (hab j).1
    · exact (hy p).1
  · unfold total guards
    simp_rw [sums]
    rw [Fintype.sum_option]
    exact hm
  · intro p
    rw [zero_mul,hg]
    exact sub_eq_zero.mpr (he p)

/-- At the zero level every sign pattern, grid point and orientation occurs. -/
theorem many (hk : 1 ≤ k) (hn : 2 ≤ n) (hd : 0 < δ) (hu : δ ≤ 1/4) :
    Nonempty (Key k n ↪ {x : Vec k n // Good δ 0 x}) := by
  letI : NeZero k := ⟨by omega⟩
  letI : NeZero n := ⟨by omega⟩
  let e := fun l : Fin n => grid_embedding hn l hd hu
  have points (q : Key k n) : ∃ x : Vec k n, Good δ 0 x ∧
      (∀ j, left x j < right x j ↔ q.2 j = true) ∧
      (∀ j, gap x j = grid (q.1 j).1) ∧
      (∀ j i, entry x (j,i) = (e (q.1 j).1 (q.1 j).2).val i) := by
    let y : DataIx k n → ℝ := fun p => (e (q.1 p.1).1 (q.1 p.1).2).val p.2
    obtain ⟨x,hx,hq,hg,hy⟩ := complete (δ:=δ) (fun j => grid (q.1 j).1) y q.2
      (fun j => grid_bounds hn _) (fun p => (e _ _).property.1 p.2)
      (fun p => (e _ _).property.2 p.2)
    exact ⟨x,hx,hq,hg,fun j i => congrFun hy (j,i)⟩
  choose f hf using points
  refine ⟨⟨fun q => ⟨f q,(hf q).1⟩,?_⟩⟩
  intro p q h
  have he : f p = f q := congrArg Subtype.val h
  apply Prod.ext
  · funext j
    have hl := (hf p).2.2.1 j
    rw [he, (hf q).2.2.1] at hl
    have hg := grid_injective hn hl
    have hi (i) := (hf p).2.2.2 j i
    have hv : ∀ i, (e (p.1 j).1 (p.1 j).2).val i = (e (p.1 j).1 (q.1 j).2).val i := by
      intro i
      rw [← hi,he,(hf q).2.2.2,hg]
    exact Prod.ext hg.symm ((e _).injective (Subtype.ext (funext hv)))
  · funext j
    have hs := (hf p).2.1 j
    rw [he,(hf q).2.1] at hs
    exact Bool.eq_iff_iff.mpr hs.symm

theorem key_size (k n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Key k n) = 2*(n*2^(n-1))^k := by
  simp only [Key, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
  rw [show n-1=n-2+1 by omega,pow_succ _ (n-2),← mul_assoc n,mul_pow (n*2^(n-2)),pow_succ _ k]
  ring

end «GL».Excess
