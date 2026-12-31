import Graph
namespace Cert
abbrev SetN := Nat → Prop
def Join (A P : SetN) : SetN := fun z => A z ∨ P z
def Pair (a b : Nat) : SetN := fun z => z = a ∨ z = b
def Two (A : SetN) (x : Nat) : Prop :=
  ∃ u v, A u ∧ A v ∧ u ≠ v ∧ Graph.adj x u = true ∧ Graph.adj x v = true
def Stuck (A P : SetN) : Prop := ∀ x, A x → Two (Join A P) x
def Safe (X P : SetN) : Prop :=
  ∀ A : SetN, (∀ x, A x → X x) → (∃ x, A x) → Stuck A P → False
def Sel (S : Nat) (x : Nat) : Prop := x < 267 ∧ S.testBit x = true
def Forest (S : Nat) : Prop :=
  ∀ A : SetN, (∀ x, A x → Sel S x) → (∃ x, A x) → (∀ x, A x → Two A x) → False

theorem mono {A B : SetN} {x : Nat} (h : Two A x) (sub : ∀ y, A y → B y) : Two B x := by
  obtain ⟨u,v,hu,hv,ne,a,b⟩ := h
  exact ⟨u,v,sub u hu,sub v hv,ne,a,b⟩

theorem restrictTwo {A B : SetN} {x : Nat} (h : Two A x) (sub : ∀ y, A y → Graph.adj x y = true → B y) : Two B x := by
  obtain ⟨u,v,hu,hv,ne,a,b⟩ := h
  exact ⟨u,v,sub u hu a,sub v hv b,ne,a,b⟩

theorem single_aux {S : Nat} (f : Forest S) (n : Nat)
    (r : Nat) (hr : Sel S r) (A : SetN) (sub : ∀ x, A x → Sel S x)
    (ne : ∃ x, A x) (st : Stuck A (fun x => x = r))
    (L : List Nat) (len : L.length ≤ n) (cov : ∀ x, A x → x ∈ L) : False := by
  induction n generalizing A r L with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    have := cov x hx
    simp [e] at this
  | succ n ih =>
    by_cases h : ∃ u, A u ∧ Graph.adj r u = true
    · obtain ⟨u,hu,ru⟩ := h
      by_cases m : ∃ v, A v ∧ v ≠ u ∧ Graph.adj r v = true
      · obtain ⟨v,hv,d,rv⟩ := m
        apply f (Join A (fun i => i = r)) _ ⟨u,Or.inl hu⟩
        · rintro x (hx | rfl)
          · exact st x hx
          · exact ⟨u,v,Or.inl hu,Or.inl hv,Ne.symm d,ru,rv⟩
        · rintro x (hx | rfl)
          · exact sub x hx
          · exact hr
      · have step : ∀ x, A x → x ≠ u → Two A x := by
          intro x hx dx
          apply restrictTwo (st x hx)
          rintro y (hy|e) a
          · exact hy
          · apply False.elim
            apply m
            exact ⟨x,hx,dx,by rw [Graph.adj_sym,← e]; exact a⟩
        have more : ∃ x, A x ∧ x ≠ u := by
          obtain ⟨v,w,hv,hw,d,a,b⟩ := st u hu
          have d1 : v ≠ u := by intro e; rw [e,Graph.adj_irrefl] at a; contradiction
          have d2 : w ≠ u := by intro e; rw [e,Graph.adj_irrefl] at b; contradiction
          rcases hv with hv|ev
          · exact ⟨v,hv,d1⟩
          rcases hw with hw|ew
          · exact ⟨w,hw,d2⟩
          exact False.elim (d (ev.trans ew.symm))
        apply ih u (sub u hu) (fun x => A x ∧ x ≠ u) (fun x h => sub x h.1)
          more _ (L.erase u)
        · rw [List.length_erase_of_mem (cov u hu)]
          omega
        · intro x hx
          exact (List.mem_erase_of_ne hx.2).mpr (cov x hx.1)
        · intro x hx
          apply mono (step x hx.1 hx.2)
          intro y hy
          by_cases e : y = u
          · exact Or.inr e
          · exact Or.inl ⟨hy,e⟩
    · apply f A sub ne
      intro x hx
      apply restrictTwo (st x hx)
      rintro y (hy|e) a
      · exact hy
      · exact False.elim (h ⟨x,hx,by rw [Graph.adj_sym,← e]; exact a⟩)

theorem single {S r : Nat} (f : Forest S) (hr : Sel S r) : Safe (Sel S) (fun x => x = r) := by
  intro A sub ne st
  exact single_aux f 267 r hr A sub ne st (List.range 267) (by simp)
    (fun x hx => List.mem_range.mpr (sub x hx).1)


theorem touches {S x y : Nat} {A : SetN} (f : Forest S) (hx : Sel S x) (hy : Sel S y)
    (sub : ∀ z, A z → Sel S z) (ne : ∃ z, A z) (st : Stuck A (Pair x y)) :
    (∃ u, A u ∧ Graph.adj x u = true) ∧ (∃ u, A u ∧ Graph.adj y u = true) := by
  constructor
  · apply Classical.byContradiction
    intro bad
    apply single f hy A sub ne
    intro z hz
    apply restrictTwo (st z hz)
    rintro w (hw | e | e) a
    · exact Or.inl hw
    · exact False.elim (bad ⟨z,hz,by rw [Graph.adj_sym,← e]; exact a⟩)
    · exact Or.inr e
  · apply Classical.byContradiction
    intro bad
    apply single f hx A sub ne
    intro z hz
    apply restrictTwo (st z hz)
    rintro w (hw | e | e) a
    · exact Or.inl hw
    · exact Or.inr e
    · exact False.elim (bad ⟨z,hz,by rw [Graph.adj_sym,← e]; exact a⟩)

theorem safe_pair {S x y : Nat} {U V : SetN} (f : Forest S)
    (hx : Sel S x) (hy : Sel S y)
    (su : ∀ z, U z → Sel S z) (sv : ∀ z, V z → Sel S z)
    (dis : ∀ z, U z → V z → False) : Safe U (Pair x y) ∨ Safe V (Pair x y) := by
  by_cases yes : Safe U (Pair x y)
  · exact Or.inl yes
  right
  intro A sa na ta
  apply yes
  intro B sb nb tb
  have ca := fun z h => sv z (sa z h)
  have cb := fun z h => su z (sb z h)
  obtain ⟨⟨ax,ha,ea⟩,⟨ay,ha',ea'⟩⟩ := touches f hx hy ca na ta
  obtain ⟨⟨bx,hb,eb⟩,⟨by',hb',eb'⟩⟩ := touches f hx hy cb nb tb
  apply f (Join (Join A B) (Pair x y)) _ ⟨ax,Or.inl (Or.inl ha)⟩
  · rintro z ((a|b)|ex|ey)
    · apply mono (ta z a)
      rintro w (h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · apply mono (tb z b)
      rintro w (h|h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · subst z
      exact ⟨ax,bx,Or.inl (Or.inl ha),Or.inl (Or.inr hb),
        fun e => dis bx (sb bx hb) (sa bx (e ▸ ha)),ea,eb⟩
    · subst z
      exact ⟨ay,by',Or.inl (Or.inl ha'),Or.inl (Or.inr hb'),
        fun e => dis by' (sb by' hb') (sa by' (e ▸ ha')),ea',eb'⟩
  · rintro z ((a|b)|ex|ey)
    · exact ca z a
    · exact cb z b
    · exact ex.symm ▸ hx
    · exact ey.symm ▸ hy


theorem no_double {X P : SetN} (s : Safe X P) {u : Nat} (hu : X u) (t : Two P u) : False := by
  apply s (fun z => z = u) (fun z h => h.symm ▸ hu) ⟨u,rfl⟩
  rintro z rfl
  exact mono t (fun _ h => Or.inr h)

theorem protect {X P : SetN} {r p : Nat} (s : Safe X P)
    (hr : X r) (hp : P p) (rp : Graph.adj r p = true) :
    Safe (fun x => X x ∧ ¬ P x ∧ x ≠ r) (Join P (fun x => x = r)) := by
  intro A sub ne st
  by_cases c : ∃ x, A x ∧ Graph.adj r x = true
  · obtain ⟨x,hx,rx⟩ := c
    apply s (Join A (fun z => z = r)) _ ⟨x,Or.inl hx⟩
    · rintro z (a|e)
      · apply mono (st z a)
        rintro w (h|h|h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      · subst z
        exact ⟨x,p,Or.inl (Or.inl hx),Or.inr hp,fun eq => (sub x hx).2.1 (eq.symm ▸ hp),rx,rp⟩
    · rintro z (a|e)
      · exact (sub z a).1
      · exact e.symm ▸ hr
  · apply s A (fun z h => (sub z h).1) ne
    intro z hz
    apply restrictTwo (st z hz)
    rintro w (h|h|e) a
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (c ⟨z,hz,by rw [Graph.adj_sym, ← e]; exact a⟩)
end Cert
