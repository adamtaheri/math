import Base

/-!
# Blocking rainbow paths

Derives the local counting estimates from the four restrictions and the
degree-four forest property. The two-center estimate is an explicit input.
-/
namespace Rainbow6.Charge

open Finset

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {col : V → V → C}
variable {v u w x y : V}

/-! ## Neighborhood color counts -/

private lemma spokeInfo (hx : x ∈ common G v u) :
    G.Adj v x ∧ G.Adj u x ∧ G.degree x ≤ 5 ∧ u ≠ v ∧ 7 ≤ G.degree u := by
  obtain ⟨hl, hout⟩ := mem_filter.mp hx
  obtain ⟨hn, hh⟩ := mem_erase.mp hout
  obtain ⟨hxu, hdu⟩ := mem_filter.mp hh
  obtain ⟨hvx, hdx⟩ := mem_filter.mp hl
  exact ⟨(G.mem_neighborFinset v x).mp hvx, ((G.mem_neighborFinset x u).mp hxu).symm,
    hdx, hn, hdu⟩

omit [DecidableEq C] in
private lemma incidentDistinct (H : Restrictions G col) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) :
    col a b ≠ col b c :=
  fun he => hne (H.proper b a c hab.symm hbc ((H.symm a b hab).symm.trans he))

private lemma paletteBound (H : Restrictions G col) (v : V) (T : Finset C) :
    ((G.neighborFinset v).filter fun x => col v x ∈ T).card ≤ T.card := by
  apply card_le_card_of_injOn (col v)
  · exact fun x hx => (mem_filter.mp hx).2
  · intro x hx y hy
    exact H.proper v x y ((G.mem_neighborFinset v x).mp (mem_filter.mp hx).1)
      ((G.mem_neighborFinset v y).mp (mem_filter.mp hy).1)

/-- A four-edge arm has three internal vertices and three colors after
its first edge. These cover all the non-low neighbors of the root. -/
private lemma atMostSix (H : Restrictions G col) (hv : 7 ≤ G.degree v) :
    m G v ≤ 6 := by
  by_cases ha : ∃ a b c d, Rainbow G col [v,a,b,c,d]
  · obtain ⟨a,b,c,d,hp⟩ := ha
    have hd := H.B v a b c d hv hp
    let U : Finset V := {a,b,c}
    let T : Finset C := {col a b,col b c,col c d}
    let W := (G.neighborFinset v).filter fun x => col v x ∈ T
    have cover : ((G.neighborFinset v).filter fun x => ¬ G.degree x ≤ 5) ⊆ U ∪ W := by
      intro x hx
      obtain ⟨hm,hx'⟩ := mem_filter.mp hx
      have hvx := (G.mem_neighborFinset v x).mp hm
      by_cases hu : x ∈ U
      · exact mem_union.mpr (Or.inl hu)
      by_cases ht : col v x ∈ T
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,ht⟩))
      exfalso
      apply hx'
      apply H.C' x v a b c d hv
      have hn := hvx.ne
      have he := H.symm v x hvx
      have had := hvx.symm
      have hc := incidentDistinct H had (List.isChain_cons_cons.mp hp.2.1).1
        (show x ≠ a by intro hh; apply hu; simp [U,hh])
      simp [Rainbow,U,T] at hp hu ht ⊢
      grind only
    exact (card_le_card cover).trans ((card_union_le U W).trans
      (Nat.add_le_add card_le_three ((paletteBound H v T).trans card_le_three)))
  · have hd := H.D v hv (fun a b c d hp => ha ⟨a,b,c,d,hp⟩)
    have hz : ((G.neighborFinset v).filter fun x => ¬ G.degree x ≤ 5) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact h' (hd x ((G.mem_neighborFinset v x).mp h))
    rw [m,hz,card_empty]
    decide

/- Disjoint color pairs at distinct high endpoints make a rainbow
four-edge path between those endpoints, contrary to restriction B. -/
omit [DecidableEq C] in
private lemma pairIntersection (H : Restrictions G col) (_hv : 7 ≤ G.degree v)
    (hx : x ∈ common G v u) (hy : y ∈ common G v w) (hne : u ≠ w) :
    hits (col v x) (col u x) (col v y) (col w y) := by
  obtain ⟨hvx,hux,hdx,huv,hdu⟩ := spokeInfo hx
  obtain ⟨hvy,hwy,hdy,hwv,hdw⟩ := spokeInfo hy
  by_contra h
  have hxv := hvx.symm
  have hyw := hwy.symm
  have e₁ := H.symm v x hvx
  have e₂ := H.symm w y hwy
  have n₁ := incidentDistinct H hux hxv huv
  have n₂ := incidentDistinct H hvy hyw hwv.symm
  have n₃ := hvx.ne
  have n₄ := hux.ne
  have n₅ := hvy.ne
  have n₆ := hwy.ne
  have h₄ : Rainbow G col [u,x,v,y,w] := by
    unfold hits at h
    simp [Rainbow]
    grind only
  have := H.B u x v y w hdu h₄
  omega

/-! ## A three-edge path after deleting a vertex or a color

The parameter `J` gives retained neighbors. On the retained vertices, each
degree drops by at most one. If every two-edge path stops, all retained
neighbors of the root have degree four in G and have at least two neighbors
amongst themselves.
-/

private lemma findThree (H : Restrictions G col)
    (J : V → Finset V) (keep : V → Prop) (hv : keep v)
    (valid : ∀ a b, b ∈ J a → G.Adj a b ∧ keep b ∧ a ∈ J b)
    (many : ∀ a, keep a → G.degree a ≤ (J a).card + 1) :
    ∃ a b c, a ∈ J v ∧ b ∈ J a ∧ c ∈ J b ∧ Rainbow G col [v,a,b,c] := by
  have lower : ∀ a, keep a → 3 ≤ (J a).card := by
    intro a ha
    have h₀ := H.minDegree a
    have h₁ := many a ha
    omega
  by_contra hn
  have stops : ∀ a ∈ J v, ∀ b ∈ J a, b ≠ v → b ∈ J v ∧ G.degree b = 4 := by
    intro a ha b hb hne
    obtain ⟨hva,_,_⟩ := valid v a ha
    obtain ⟨hab,hkb,_⟩ := valid a b hb
    let W := (J b).filter fun c => col b c = col v a
    have hw : W.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
      exact H.proper b x y (valid b x h₁).1 (valid b y h₃).1 (h₂.trans h₄.symm)
    have sub : J b ⊆ ({a,v} : Finset V) ∪ W := by
      intro c hc
      by_cases hpp : c ∈ ({a,v} : Finset V)
      · exact mem_union.mpr (Or.inl hpp)
      by_cases hcc : col b c = col v a
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hc,hcc⟩))
      exfalso
      apply hn
      refine ⟨a,b,c,ha,hb,hc,?_⟩
      have hbc := (valid b c hc).1
      have hc₁ := incidentDistinct H hva hab hne.symm
      have hc₂ := incidentDistinct H hab hbc
        (show a ≠ c by intro he; apply hpp; simp [he])
      have n₁ := hva.ne
      have n₂ := hab.ne
      have n₃ := hbc.ne
      simp [Rainbow] at hpp ⊢
      grind only
    have h₃ : (({a,v} : Finset V) ∪ W).card ≤ 3 :=
      (card_union_le _ _).trans (Nat.add_le_add card_le_two hw)
    have he := eq_of_subset_of_card_le sub (h₃.trans (lower b hkb))
    have hvr : v ∈ J b := by
      rw [he]
      exact mem_union.mpr (Or.inl (by simp))
    refine ⟨(valid b v hvr).2.2, ?_⟩
    have h₄ := many b hkb
    have h₅ := H.minDegree b
    rw [he] at h₄
    omega
  have within : ∀ a ∈ J v, 2 ≤ ((J a).erase v).card := by
    intro a ha
    obtain ⟨_,hka,hav⟩ := valid v a ha
    have hl := lower a hka
    rw [card_erase_of_mem hav]
    omega
  have four : ∀ a ∈ J v, G.degree a = 4 := by
    intro a ha
    have hs := within a ha
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((J a).erase v).card by omega)
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    exact (stops b (stops a ha b hb' hne).1 a (valid a b hb').2.2
      (valid v a ha).1.ne.symm).2
  have hsize := lower v hv
  obtain ⟨a,ha,hsmall⟩ := H.forest (J v)
    (card_pos.mp (show 0 < (J v).card by omega)) four
  have sub : (J a).erase v ⊆ G.neighborFinset a ∩ J v := by
    intro b hb
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    exact mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr (valid a b hb').1,
      (stops a ha b hb' hne).1⟩
  have hbad := (within a ha).trans ((card_le_card sub).trans hsmall)
  omega

private lemma avoidingVertex (H : Restrictions G col) (hne : v ≠ u) :
    ∃ a b c, Rainbow G col [v,a,b,c] ∧ a ≠ u ∧ b ≠ u ∧ c ≠ u := by
  let J := fun a => if a = u then (∅ : Finset V) else (G.neighborFinset a).erase u
  have valid : ∀ a b, b ∈ J a → G.Adj a b ∧ b ≠ u ∧ a ∈ J b := by
    intro a b h
    by_cases ha : a = u
    · simp [J,ha] at h
    rw [show J a = _ from ite_eq_right ha] at h
    obtain ⟨hb,hab⟩ := mem_erase.mp h
    have he := (G.mem_neighborFinset a b).mp hab
    refine ⟨he,hb,?_⟩
    simp [J,hb,ha,he.symm]
  have many : ∀ a, a ≠ u → G.degree a ≤ (J a).card + 1 := by
    intro a ha
    change G.degree a ≤ (if a = u then ∅ else (G.neighborFinset a).erase u).card + 1
    rw [ite_eq_right ha, ← G.card_neighborFinset_eq_degree a]
    by_cases hu : u ∈ G.neighborFinset a
    · rw [card_erase_of_mem hu]
      omega
    · rw [erase_eq_of_notMem hu]
      omega
  obtain ⟨a,b,c,ha,hb,hc,hp⟩ :=
    findThree H J (fun x => x ≠ u) hne valid many
  exact ⟨a,b,c,hp,(valid v a ha).2.1,(valid a b hb).2.1,(valid b c hc).2.1⟩

private lemma avoidingColor (H : Restrictions G col) (v : V) (β : C) :
    ∃ a b c, Rainbow G col [v,a,b,c] ∧ col v a ≠ β ∧ col a b ≠ β ∧ col b c ≠ β := by
  let J := fun a => (G.neighborFinset a).filter fun x => col a x ≠ β
  have valid : ∀ a b, b ∈ J a → G.Adj a b ∧ True ∧ a ∈ J b := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have he := (G.mem_neighborFinset a b).mp h₁
    refine ⟨he,trivial,mem_filter.mpr ⟨(G.mem_neighborFinset b a).mpr he.symm,?_⟩⟩
    exact fun heq => h₂ ((H.symm a b he).trans heq)
  have many : ∀ a, True → G.degree a ≤ (J a).card + 1 := by
    intro a _
    have hl : ((G.neighborFinset a).filter fun x => col a x = β).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hy
      exact H.proper a x y ((G.mem_neighborFinset a x).mp h₁)
        ((G.mem_neighborFinset a y).mp h₃) (h₂.trans h₄.symm)
    have he := card_filter_add_card_filter_not (s := G.neighborFinset a)
      (fun x => col a x = β)
    rw [G.card_neighborFinset_eq_degree] at he
    change _ + (J a).card = _ at he
    omega
  obtain ⟨a,b,c,ha,hb,hc,hp⟩ :=
    findThree (v := v) H J (fun _ => True) trivial valid many
  exact ⟨a,b,c,hp,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩

/-! ## Blocking a high endpoint -/

/-- Three arm vertices, two remaining initial colors, and all three
terminal colors cover the common low neighbors. -/
private lemma atMostEight (H : Restrictions G col) (v u : V) :
    (common G v u).card ≤ 8 := by
  by_cases hs : (common G v u).Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨_,_,_,hne,hdu⟩ := spokeInfo hz
    obtain ⟨a,b,c,hp,ha,hb,hc⟩ := avoidingVertex H hne.symm
    let U : Finset V := {a,b,c}
    let T : Finset C := {col a b,col b c}
    let W : Finset C := {col v a,col a b,col b c}
    let P := (G.neighborFinset v).filter fun x => col v x ∈ T
    let Q := (G.neighborFinset u).filter fun x => col u x ∈ W
    have cover : common G v u ⊆ U ∪ (P ∪ Q) := by
      intro x hx
      obtain ⟨hvx,hux,_,_,_⟩ := spokeInfo hx
      by_cases hu : x ∈ U
      · exact mem_union.mpr (Or.inl hu)
      by_cases ht : col v x ∈ T
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr
          ⟨(G.mem_neighborFinset v x).mpr hvx,ht⟩))))
      by_cases hw : col u x ∈ W
      · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨(G.mem_neighborFinset u x).mpr hux,hw⟩))))
      exfalso
      apply H.A u x v a b c hdu
      have hxv := hvx.symm
      have h₁ := hvx.ne
      have h₂ := hux.ne
      have h₃ := incidentDistinct H hux hxv hne
      have he := H.symm v x hvx
      have h₄ := incidentDistinct H hxv (List.isChain_cons_cons.mp hp.2.1).1
        (show x ≠ a by intro hh; apply hu; simp [U,hh])
      simp [Rainbow,U,T,W] at hp hu ht hw ⊢
      grind only
    have hP : P.card ≤ 2 := (paletteBound H v T).trans card_le_two
    have hQ : Q.card ≤ 3 := (paletteBound H u W).trans card_le_three
    have hU : U.card ≤ 3 := card_le_three
    have h₁ := (card_le_card cover).trans (card_union_le U (P ∪ Q))
    have h₂ := card_union_le P Q
    omega
  · rw [not_nonempty_iff_eq_empty.mp hs,card_empty]
    decide

/- For a fixed second color, at most one low-to-high matching edge
can touch each prescribed vertex. A touch at the low end and a touch
at the high end are mutually exclusive by the degree thresholds. -/
private lemma atMostFive (H : Restrictions G col) (v : V) (β : C) :
    (second G col v β).card ≤ 5 := by
  obtain ⟨a,b,c,hp,ha,hb,hc⟩ := avoidingColor H v β
  let touch := fun t => (low G v).filter fun z =>
    z = t ∨ (z ∈ common G v t ∧ col t z = β)
  have single : ∀ t, (touch t).card ≤ 1 := by
    intro t
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    have hdx := (mem_filter.mp hx₁).2
    have hdy := (mem_filter.mp hy₁).2
    rcases hx₂ with rfl | ⟨hx₃,hxe⟩
    · rcases hy₂ with rfl | ⟨hy₃,_⟩
      · rfl
      · obtain ⟨_,_,_,_,hdt⟩ := spokeInfo hy₃
        omega
    · obtain ⟨_,htx,_,_,hdt⟩ := spokeInfo hx₃
      rcases hy₂ with rfl | ⟨hy₃,hye⟩
      · omega
      · exact H.proper _ x y htx (spokeInfo hy₃).2.1 (hxe.trans hye.symm)
  let T : Finset C := {col a b,col b c}
  let P := (G.neighborFinset v).filter fun x => col v x ∈ T
  have cover : second G col v β ⊆ touch a ∪ (touch b ∪ (touch c ∪ P)) := by
    intro x hx
    obtain ⟨hl,u,hu,he⟩ := mem_filter.mp hx
    have hcommon : x ∈ common G v u := mem_filter.mpr ⟨hl,hu⟩
    obtain ⟨hvx,hux,_,hne,hdu⟩ := spokeInfo hcommon
    have touched : ∀ t, x = t ∨ u = t → x ∈ touch t := by
      rintro t (rfl | rfl)
      · exact mem_filter.mpr ⟨hl,Or.inl rfl⟩
      · exact mem_filter.mpr ⟨hl,Or.inr ⟨hcommon,he⟩⟩
    by_cases h₁ : x = a ∨ u = a
    · exact mem_union.mpr (Or.inl (touched a h₁))
    by_cases h₂ : x = b ∨ u = b
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (touched b h₂))))
    by_cases h₃ : x = c ∨ u = c
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr
        (mem_union.mpr (Or.inl (touched c h₃))))))
    by_cases ht : col v x ∈ T
    · have hm : x ∈ P := mem_filter.mpr ⟨(G.mem_neighborFinset v x).mpr hvx,ht⟩
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hm)))))
    exfalso
    apply H.A u x v a b c hdu
    have hxv := hvx.symm
    have hn₁ := hvx.ne
    have hn₂ := hux.ne
    have hn₃ := incidentDistinct H hux hxv hne
    have hvx' := H.symm v x hvx
    have hn₄ := incidentDistinct H hxv (List.isChain_cons_cons.mp hp.2.1).1
      (fun h => h₁ (Or.inl h))
    simp [Rainbow,T] at hp ht ⊢
    grind only
  have hP : P.card ≤ 2 := (paletteBound H v T).trans card_le_two
  have h₁ := (card_le_card cover).trans (card_union_le (touch a) _)
  have h₂ := card_union_le (touch b) (touch c ∪ P)
  have h₃ := card_union_le (touch c) P
  have ha' := single a
  have hb' := single b
  have hc' := single c
  omega

/-- The local hypotheses used by discharging follow from the four restrictions
and the two-center bound. -/
theorem local_of_restrictions (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : V → V → C) (H : Restrictions G col)
    (hpair : ∀ v u, 7 ≤ G.degree v → (common G v u).Nonempty →
      m G v ≤ 2 + (if G.Adj v u then 1 else 0) ∧
      (m G v = 3 → (common G v u).card ≤ 4 ∧
        ((common G v u).filter fun x => G.degree x = 5).card ≤ 1)) :
    Local G col where
  minDegree := H.minDegree
  proper := H.proper
  symm := H.symm
  six := fun _ hv => atMostSix H hv
  pair := hpair
  eight := fun v u _ => atMostEight H v u
  five := fun v b _ => atMostFive H v b
  intersect := fun _ _ _ _ _ hv hx hy hne => pairIntersection H hv hx hy hne

#print axioms local_of_restrictions

end Rainbow6.Charge

