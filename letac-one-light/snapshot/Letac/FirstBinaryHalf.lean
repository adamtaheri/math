module
public import Letac.FirstRoom
public import Letac.Modular
import Letac.FirstCycle
import Letac.Pairing

/-!
The strict half bound in either orientation and for all first lengths.
A full outer window immediately below a prefix endpoint must propagate
to the next prefix endpoint, contradicting the light term at the last gap.
-/
public section
noncomputable section
namespace Letac.One
open Finset Polynomial Digit

namespace PrefixEnd

private def point (z : ℤ) : ℝ := if z = 0 then 1 else 0

private theorem nonneg (z : ℤ) : 0 ≤ point z := by unfold point; split <;> norm_num

private def Grid (D : One) (ds : List Digit) : Prop :=
  (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) = (ds.map Digit.poly).prod

private theorem attained {D : One} {ds : List Digit} (hp : Grid D ds) {z : ℤ} :
    (∃ i ≤ D.p, D.u i = z) ↔ 0 < spread ds point z := by
  rw [D.spread_eq _ hp]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact sum_pos' (fun _ _ => nonneg _) ⟨i,mem_range.mpr (by omega),by simp [point]⟩
  · intro h
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),?_⟩
    simp [point] at hi'
    omega

private theorem head_term (d : Digit) (ds : List Digit) {k : ℕ} (hk : k < d.len) (z : ℤ) :
    spread ds point (z-(k:ℤ)*d.stride) ≤ spread (d::ds) point z := by
  rw [spread_cons,block]
  exact single_le_sum (f := fun j : ℕ => spread ds point (z-(j:ℤ)*d.stride))
    (fun _ _ => (nonneg _).trans (spread_le _ nonneg _)) (mem_range.mpr hk)

private theorem top_term (l s : List Digit) (z : ℤ) :
    spread s point (z-span l) ≤ spread (l++s) point z := by
  induction l generalizing z with
  | nil => simp [span]
  | cons d l ih =>
    have hd := d.hlen
    have h := head_term d (l++s) (k:=d.len-1) (by omega) z
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul] at h
    rw [span,List.cons_append,← sub_sub]
    exact (ih _).trans h

private theorem takeHead {d : Digit} {s : List Digit} {z : ℤ}
    (h : spread (d::s) point z ≠ 0) :
    ∃ y : ℤ, 0 ≤ z-y ∧ z+d.stride ≤ y+(d.len:ℤ)*d.stride ∧ spread s point y ≠ 0 ∧
      (z=y ∨ y+d.stride ≤ z) := by
  rw [spread_cons,block] at h
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have := mem_range.mp hi
  have hm := mul_le_mul_of_nonneg_right (show (i:ℤ)+1 ≤ d.len by omega) d.hstride.le
  rw [add_mul,one_mul] at hm
  have := mul_nonneg (Int.natCast_nonneg i) d.hstride.le
  refine ⟨_,by omega,by omega,hne,?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|hi'
  · simp
  · have hh := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ i by omega) d.hstride.le
    omega

private theorem base {s : List Digit} {z u : ℤ} (hs : ∀ d ∈ s, u ≤ d.stride)
    (h : spread s point z ≠ 0) : 0 ≤ z ∧ (z = 0 ∨ u ≤ z) := by
  induction s generalizing z with
  | nil =>
    simp [spread_nil,point] at h
    omega
  | cons d s ih =>
    obtain ⟨y,hy,_,hne,hh⟩ := takeHead h
    have := ih (fun e he => hs e (List.mem_cons_of_mem _ he)) hne
    have := hs d (by simp)
    omega

private theorem skip (l : List Digit) {s : List Digit} {z u : ℤ}
    (hs : ∀ d ∈ s, u ≤ d.stride) (h : spread (l++s) point z ≠ 0) :
    z ≤ span l ∨ u ≤ z := by
  induction l generalizing z with
  | nil =>
    rw [List.nil_append] at h
    rw [span]
    exact (base hs h).2.imp_left Eq.le
  | cons d l ih =>
    rw [List.cons_append] at h
    obtain ⟨y,hy,hm,hne,_⟩ := takeHead h
    have := ih hne
    rw [span]; omega

private theorem span_append (l s : List Digit) : span (l++s) = span l + span s := by
  induction l with
  | nil => simp [span]
  | cons d l ih => simp [span,ih,add_assoc]

private theorem boundary {D : One} {l s : List Digit} {u : Digit}
    (hp : Grid D (l++u::s)) (hc : (u::s).IsChain separated)
    (hl : span l < u.stride) : D.b (D.t+(u.stride-span l)) = D.a := by
  have hh : ∀ d ∈ u::s, u.stride ≤ d.stride := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · have := later_strides hc d hd
      have := u.wid
      have := u.hstride
      omega
  have ha : ∃ i ≤ D.p, D.u i = span l := by
    apply (attained hp).mpr
    refine lt_of_lt_of_le ?_ (top_term l (u::s) (span l))
    rw [sub_self]
    exact lt_of_lt_of_le (by simp [point] : 0 < point 0) (spread_le _ nonneg _)
  have hb : ∃ j ≤ D.p, D.u j = u.stride := by
    apply (attained hp).mpr
    have heq : ((l++u::s).map Digit.poly).prod = ((u::(l++s)).map Digit.poly).prod := by
      simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
      ac_rfl
    rw [spread_same heq]
    refine lt_of_lt_of_le ?_ (head_term _ _ u.hlen _)
    simp only [Nat.cast_one,one_mul,sub_self]
    exact lt_of_lt_of_le (by simp [point] : 0 < point 0) (spread_le _ nonneg _)
  obtain ⟨i,hi,hi'⟩ := ha
  obtain ⟨j,hj,hj'⟩ := hb
  have hr := D.hr
  have hij : i < j := by
    rcases lt_trichotomy i j with h|h|h
    · exact h
    · subst j; omega
    · have := D.sep h hi; omega
  have he : j = i+1 := by
    by_contra! hn
    have := D.step i (by omega)
    have := D.sep (show i+1 < j by omega) hj
    have ht := (attained hp (z:=D.u (i+1))).mp ⟨i+1,by omega,rfl⟩
    have := skip l hh ht.ne'
    omega
  have hm := D.translated D.b0 (by omega) hj hij
  rw [ite_eq_left he,hi',hj',add_zero,add_sub_assoc] at hm
  exact hm

private theorem both_labels {D : One} {l s : List Digit} {v : Digit}
    (hp : Grid D (l++(s++[v]))) :
    (∃ i ≤ D.p, D.u i = span l) ∧ (∃ j ≤ D.p, D.u j = span l + v.stride) := by
  constructor
  · apply (attained hp).mpr
    refine lt_of_lt_of_le ?_ (top_term l _ _)
    rw [sub_self]
    exact lt_of_lt_of_le (by simp [point] : 0 < point 0) (spread_le _ nonneg _)
  · apply (attained hp).mpr
    refine lt_of_lt_of_le ?_ (top_term l _ _)
    rw [add_sub_cancel_left]
    have heq : ((s++[v]).map Digit.poly).prod = ((v::s).map Digit.poly).prod := by
      simp [mul_comm]
    rw [spread_same heq]
    refine lt_of_lt_of_le ?_ (head_term _ _ v.hlen _)
    simp only [Nat.cast_one,one_mul,sub_self]
    exact lt_of_lt_of_le (by simp [point] : 0 < point 0) (spread_le _ nonneg _)

private theorem light_window (S : Strip) {x : ℤ} (hx : 0 < S.D.b x) :
    S.W (S.D.t+x) < 1 ∧ S.W (S.D.t+x-S.v) < 1 := by
  have hb := block.two (r := S.v) (L := S.e.len) (k := 1) S.e.hlen (by decide)
    S.Wn (S.D.t+x)
  rw [Nat.cast_one,one_mul] at hb
  have h : S.W (S.D.t+x) + S.W (S.D.t+x-S.v) ≤ S.T x := hb
  have hp := mul_pos S.D.ha hx
  have hu : S.T x + S.D.a * S.D.b x ≤ 1 := by
    change S.C x ≤ 1
    rcases S.cbin x with h|h <;> linarith only [h]
  constructor <;> linarith only [hu,hp,h,S.Wn (S.D.t+x),S.Wn (S.D.t+x-S.v)]

private theorem lift_window (D : One) (l s : List Digit) (u : Digit) (x : ℤ)
    (hz : spread (l++u::s) D.b (x-((u.len:ℤ)*u.stride-u.stride)) = 0) :
    spread (l++u::s) D.b x ≤ spread (l++u::s) D.b (x+u.stride) := by
  have heq : ((l++u::s).map Digit.poly).prod = ((u::(l++s)).map Digit.poly).prod := by
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    ac_rfl
  rw [spread_same heq,spread_cons] at hz
  simp only [spread_same heq,spread_cons]
  have hn (z : ℤ) : 0 ≤ spread (l++s) D.b z := (D.bn z).trans (spread_le _ D.bn _)
  have h := block.diff u.stride u.len (spread (l++s) D.b) (x+u.stride)
  rw [add_sub_cancel_right,show x+u.stride-(u.len:ℤ)*u.stride =
    x-((u.len:ℤ)*u.stride-u.stride) by omega] at h
  have hb := block.first (r:=u.stride) (L:=u.len) (by have := u.hlen; omega)
    hn (x-((u.len:ℤ)*u.stride-u.stride))
  linarith only [hz,h,hb,hn (x+u.stride)]

/-- Starting at any nonempty prefix and successively filling the next
digit forces an obstruction at the last gap. -/
private theorem prefix_zero (S : Strip) (l s : List Digit)
    (hc : (s++[S.e]).IsChain separated)
    (hl : 0 < span l) (hu : ∀ u ∈ s++[S.e], span l < u.stride)
    (hp : Grid S.D (l++(s++[S.e]))) (ht : S.D.t < S.N)
    (hw : ∀ n, S.W n = spread (l++s) S.D.b n) :
    S.W (S.D.t+(S.D.t-span l)) = 0 := by
  have conclude (l s : List Digit) (hl : 0 < span l) (hp : Grid S.D (l++(s++[S.e])))
      (h : S.W (S.D.t+(S.D.t-span l)) < 1) : S.W (S.D.t+(S.D.t-span l)) = 0 := by
    obtain ⟨hy,hyv⟩ := both_labels hp
    have h0 : ∃ i ≤ S.D.p, S.D.u i = 0 := ⟨0,Nat.zero_le _,S.D.u0⟩
    have hv := S.e.hstride
    have hz : S.D.b (S.D.t-span l) = 0 := by simpa using S.D.grid_sub (.inr rfl) h0 hy hl
    have hz' : S.D.b (S.D.t-span l-S.v) = 0 := by
      rw [sub_sub]
      simpa using S.D.grid_sub (.inr rfl) h0 hyv (by omega)
    exact (S.prev_binary (by omega) hz hz').resolve_right h.ne
  induction s generalizing l with
  | nil =>
    apply conclude l [] hl hp
    have hp' : Grid S.D (l++[S.e]) := hp
    have h := boundary hp' hc (hu S.e (by simp))
    have hi := (light_window S (h.symm ▸ S.D.ha : 0 < S.D.b (S.D.t+(S.e.stride-span l)))).2
    rw [show S.D.t+(S.D.t+(S.e.stride-span l))-S.v=S.D.t+(S.D.t-span l) by
      unfold Strip.v; omega] at hi
    exact hi
  | cons u s ih =>
    apply conclude l (u::s) hl hp
    have hcu : (u::(s++[S.e])).IsChain separated := hc
    have hu' := hu u (by simp)
    have h := boundary (l:=l) (u:=u) (s:=s++[S.e]) hp hcu hu'
    have hi := (light_window S (h.symm ▸ S.D.ha : 0 < S.D.b (S.D.t+(u.stride-span l)))).1
    have hs : span (l++[u]) = span l + ((u.len:ℤ)*u.stride-u.stride) := by
      simp [span_append,span]
    have hc' : (s++[S.e]).IsChain separated := hcu.tail
    have hz := ih (l++[u]) hc' (by have := u.wid; have := u.hstride; omega)
      (fun w hw => by have := later_strides hcu w hw; omega)
      (by simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using hp)
      (by simpa only [List.append_assoc,List.singleton_append] using hw)
    rw [show S.D.t+(S.D.t+(u.stride-span l))=S.D.t+(S.D.t-span l)+u.stride by omega,
      hw] at hi
    rw [hw,hs,show S.D.t+(S.D.t-(span l+((u.len:ℤ)*u.stride-u.stride))) =
      S.D.t+(S.D.t-span l)-((u.len:ℤ)*u.stride-u.stride) by omega] at hz
    rw [hw]
    exact (lift_window S.D l s u _ hz).trans_lt hi

private theorem split_end (e : Digit) (ds : List Digit) :
    ∃ s : List Digit, ∃ v : Digit, e::ds = s++[v] := by
  induction ds generalizing e with
  | nil => exact ⟨[],e,rfl⟩
  | cons d ds ih =>
    obtain ⟨s,v,h⟩ := ih d
    exact ⟨e::s,v,by simp [h]⟩

private theorem strip_bound (S : Strip) (s : List Digit)
    (hc : (S.d::(s++[S.e])).IsChain separated) (hr : S.r = S.D.r)
    (hp : Grid S.D (S.d::(s++[S.e]))) (hw : ∀ n, S.W n = spread (S.d::s) S.D.b n) :
    S.D.a < 1/2 := by
  have he : (S.d.len:ℤ)*S.r + span s < S.v := by
    suffices h : ∀ (l : List Digit) (d v : Digit),
        (d::(l++[v])).IsChain separated → (d.len:ℤ)*d.stride+span l < v.stride from
      h s _ _ hc
    intro l
    induction l with
    | nil =>
      intro d v h
      simpa [span,separated] using ((List.isChain_cons_cons.mp h).1 : (d.len:ℤ)*d.stride < v.stride)
    | cons u l ih =>
      intro d v h
      obtain ⟨hs,hc'⟩ := List.isChain_cons_cons.mp h
      unfold separated at hs
      have := ih u v hc'
      rw [span]
      omega
  have ht : S.D.t < S.N := by
    have hl := S.D.lt_end
    rw [S.D.length_eq _ hp,span,span_append,span,span] at hl
    unfold Strip.N Strip.v
    unfold Strip.v Strip.r at he
    have := S.d.hstride
    omega
  have hd := S.d.wid
  have hrp := S.d.hstride
  have hz := prefix_zero S [S.d] s hc.tail
    (by rw [span,span]; omega)
    (fun u hu => by rw [span,span]; have := later_strides hc u hu; omega)
    hp ht hw
  rw [span,span,add_zero] at hz
  have hv := S.e.hstride
  have hL := S.e.hlen
  have g : (∑ i ∈ range (S.D.p+1), (X : ℤ[X]) ^ (S.D.u i).toNat) =
      S.e.poly * (S.d.poly * (s.map Digit.poly).prod) := by
    simp only [Grid,List.map_append,List.prod_append,List.map_cons,List.prod_cons,
      List.map_nil,List.prod_nil,mul_one] at hp ⊢
    rw [hp]
    ac_rfl
  have hu : ∃ i ≤ S.D.p, S.D.u i = S.v := by
    simpa [Strip.v] using S.D.grid_member _ _ _ g 1 0 hL (by have := S.d.hlen;omega)
  have hm : ∃ i ≤ S.D.p, S.D.u i = S.N-S.v := by
    simpa [Strip.N,Strip.v,Nat.cast_sub (show 1 ≤ S.e.len by omega),sub_mul] using
      S.D.grid_member _ _ _ g (S.e.len-1) 0 (by omega) (by have := S.d.hlen;omega)
  have h0 : ∃ i ≤ S.D.p, S.D.u i = 0 := ⟨0,Nat.zero_le _,S.D.u0⟩
  have hh : S.D.r < S.v := by
    have := S.hlast
    have := S.hv
    have := S.hr
    unfold Strip.last at *
    omega
  have h1 : S.D.b (S.D.t-S.v) = 0 := by
    simpa using S.D.grid_sub (.inr rfl) h0 hu (S.D.hr.trans hh)
  have h2 := S.D.grid_add (x:=S.D.t) (.inr rfl) hu (S.D.hr.trans hh) (.inl hh)
  have h3 : S.D.b (S.D.t+S.v-S.N) = 0 := by
    have hN : 2*S.v ≤ S.N := S.e.wid
    have hp' := S.D.hr
    rw [show S.D.t+S.v-S.N=S.D.t+0-(S.N-S.v) by omega]
    exact S.D.grid_sub (.inr rfl) h0 hm (by omega)
  have hb : S.D.b S.D.t = 1-S.D.a := by simpa using S.D.low_unit S.D.hr S.D.b0
  have hb' : 0 < S.D.b S.D.t := by rw [hb]; exact sub_pos.mpr S.D.small
  obtain ⟨hval,hwt,_⟩ := S.pair_values ht hb' h1 h2 h3
  have hn := S.diff (S.D.t+(S.D.t+S.r))
  rw [show S.D.t+(S.D.t+S.r)-S.r = S.D.t+S.D.t by omega,
    show S.D.t+(S.D.t+S.r)-S.width=S.D.t+(S.D.t-((S.d.len:ℤ)*S.d.stride-S.d.stride))
    by unfold Strip.width Strip.r; omega] at hn
  have hle := S.wW (S.D.t+(S.D.t-((S.d.len:ℤ)*S.d.stride-S.d.stride)))
  rw [hz] at hle
  have hu' : S.T S.D.t ≤ S.T (S.D.t+S.r) := by
    linarith only [hn,hwt,hle,S.wn (S.D.t+(S.D.t+S.r)),S.WT (S.D.t+S.r)]
  have hi : S.C (S.D.t+S.r) ≤ 1 := by
    rcases S.cbin (S.D.t+S.r) with h|h <;> linarith only [h]
  unfold Strip.C at hi
  rw [show S.D.b (S.D.t+S.r) = S.D.a by rw [hr,S.D.first_gap_mass]] at hi
  rw [hb] at hval
  have he : S.D.a * 2 ≠ 1 := by simpa using S.D.no_reciprocal 2 (by decide)
  by_contra! h
  have hg : 1 < S.D.a * 2 := lt_of_le_of_ne (by linarith only [h]) (Ne.symm he)
  nlinarith only [hi,hu',hval,mul_pos S.D.ha (sub_pos.mpr hg)]

end PrefixEnd

/-- The strict half bound for any separated chain with two or more
digits. No orientation and no restriction on the first length is needed. -/
theorem chain_half (D : One) {d e : Digit} {ds : List Digit}
    (hc : (d::e::ds).IsChain separated)
    (hp : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      ((d::e::ds).map Digit.poly).prod) : D.a < 1/2 := by
  have hr := D.first_stride hc hp
  obtain ⟨s,v,h⟩ := PrefixEnd.split_end e ds
  rw [h] at hp hc
  have hs : separated d v := later_strides hc v (by simp)
  have hpol : (∑ i ∈ range (D.p+1), (X : ℤ[X]) ^ (D.u i).toNat) =
      v.poly * (d.poly * (s.map Digit.poly).prod) := by
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,List.map_nil,
      List.prod_nil,mul_one] at hp
    rw [hp]
    ac_rfl
  have ht := hr.le.trans D.ht.le
  have he := D.extracted d v s hs ht hpol
  let S : Strip := ⟨D,d,v,hs,ht,spread s D.b,he.1,he.2.1,he.2.2⟩
  exact PrefixEnd.strip_bound S s hc hr hp (fun n => (spread_cons d s D.b n).symm)

end Letac.One
