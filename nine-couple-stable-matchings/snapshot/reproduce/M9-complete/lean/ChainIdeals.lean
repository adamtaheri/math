/-
The order-ideal upper reduction and coverage of all stable pairs.
Prepared under the author’s direction. OpenAI Codex wrote
and checked this Lean development. See the accompanying README.
-/
import Std

namespace MarriageChain

abbrev Matching (n : Nat) := Fin n → Fin n
abbrev RankTable (n : Nat) := Fin n → Fin n → Nat

structure Profile (n : Nat) where
  men : RankTable n
  women : RankTable n
  strictM : ∀ (i j k : Fin n), men i j = men i k → j = k
  strictW : ∀ (i j k : Fin n), women i j = women i k → j = k

variable {n : Nat}

def Perfect (x : Matching n) : Prop :=
  (∀ i j, x i = x j → i = j) ∧ (∀ j, ∃ i, x i = j)

/-- As h varies, the woman x h varies over all women with her husband h. -/
def Stable (P : Profile n) (x : Matching n) : Prop :=
  Perfect x ∧ ∀ i h, ¬ (P.men i (x h) < P.men i (x i) ∧
                        P.women (x h) i < P.women (x h) h)

def rank (P : Profile n) (x : Matching n) (i : Fin n) : Nat := P.men i (x i)

def Below (P : Profile n) (x y : Matching n) : Prop :=
  ∀ i, rank P x i ≤ rank P y i

/-- Explicit stable lattice assumption, in the men's rank coordinates. -/
structure LatticeLaws (P : Profile n) : Prop where
  meet : ∀ x y, Stable P x → Stable P y →
    ∃ z, Stable P z ∧ ∀ i, rank P z i = min (rank P x i) (rank P y i)
  join : ∀ x y, Stable P x → Stable P y →
    ∃ z, Stable P z ∧ ∀ i, rank P z i = max (rank P x i) (rank P y i)

/-- Only indices 0 through len are used. Repeated steps are harmless. -/
structure Chain (P : Profile n) where
  len : Nat
  atIndex : Nat → Matching n
  member : ∀ k, k ≤ len → Stable P (atIndex k)
  least : ∀ x, Stable P x → Below P (atIndex 0) x
  greatest : ∀ x, Stable P x → Below P x (atIndex len)
  ordered : ∀ a b, a ≤ b → b ≤ len → Below P (atIndex a) (atIndex b)
  cover : ∀ k, k < len → ∀ y, Stable P y → Below P (atIndex k) y →
    Below P y (atIndex (k+1)) → y = atIndex k ∨ y = atIndex (k+1)

variable {P : Profile n}

def Changed (C : Chain P) (k : Nat) (i : Fin n) : Prop :=
  rank P (C.atIndex k) i < rank P (C.atIndex (k+1)) i

def Selected (C : Chain P) (x : Matching n) (k : Nat) : Prop :=
  ∃ i, Changed C k i ∧ rank P (C.atIndex (k+1)) i ≤ rank P x i

/-- For every stable matching and every step, all participants agree on
which side of that step their ranks lie. This is derived, not assumed. -/
theorem clamp (L : LatticeLaws P) (C : Chain P) {x : Matching n}
    (hx : Stable P x) {k : Nat} (hk : k < C.len) :
    (∀ i, Changed C k i → rank P x i ≤ rank P (C.atIndex k) i) ∨
    (∀ i, Changed C k i → rank P (C.atIndex (k+1)) i ≤ rank P x i) := by
  obtain ⟨y,hy,ey⟩ := L.join (C.atIndex k) x (C.member k (by omega)) hx
  obtain ⟨z,hz,ez⟩ := L.meet y (C.atIndex (k+1)) hy (C.member (k+1) hk)
  have med (i) : rank P z i =
      min (max (rank P (C.atIndex k) i) (rank P x i)) (rank P (C.atIndex (k+1)) i) := by
    rw [ez i, ey i]
  have lo : Below P (C.atIndex k) z := by
    intro i
    have h := C.ordered k (k+1) (by omega) hk i
    rw [med i]
    omega
  have hi : Below P z (C.atIndex (k+1)) := by
    intro i
    rw [med i]
    omega
  rcases C.cover k hk z hz lo hi with e | e
  · left
    intro i h
    unfold Changed at h
    have h' := med i
    rw [e] at h'
    omega
  · right
    intro i h
    unfold Changed at h
    have h' := med i
    rw [e] at h'
    omega

theorem selected_iff (L : LatticeLaws P) (C : Chain P) {x : Matching n}
    (hx : Stable P x) {k : Nat} (hk : k < C.len)
    {i : Fin n} (h : Changed C k i) :
    Selected C x k ↔ rank P (C.atIndex (k+1)) i ≤ rank P x i := by
  constructor
  · rintro ⟨j,hj,ge⟩
    rcases clamp L C hx hk with lo | hi
    · have b := lo j hj
      unfold Changed at hj
      omega
    · exact hi i h
  · exact fun ge => ⟨i,h,ge⟩

/-- A rank below a chain endpoint was visited at some index up to it. -/
theorem visited (L : LatticeLaws P) (C : Chain P) {x : Matching n}
    (hx : Stable P x) (i : Fin n) (j : Nat) (hj : j ≤ C.len)
    (h : rank P x i ≤ rank P (C.atIndex j) i) :
    ∃ k, k ≤ j ∧ x i = C.atIndex k i := by
  induction j with
  | zero =>
    exact ⟨0,(Nat.le_refl _),P.strictM i _ _ (Nat.le_antisymm h (C.least x hx i))⟩
  | succ j ih =>
    rcases Nat.lt_or_ge (rank P (C.atIndex j) i) (rank P x i) with later | old
    · have change : Changed C j i := Nat.lt_of_lt_of_le later h
      rcases clamp L C hx hj with lo | hi
      · exact False.elim (Nat.not_le_of_lt later (lo i change))
      · exact ⟨j+1,(Nat.le_refl _),P.strictM i _ _ (Nat.le_antisymm h (hi i change))⟩
    · obtain ⟨k,hk,e⟩ := ih (by omega) old
      exact ⟨k, by omega, e⟩

theorem stable_pair_iff (L : LatticeLaws P) (C : Chain P) (i w : Fin n) :
    (∃ x, Stable P x ∧ x i = w) ↔ ∃ k, k ≤ C.len ∧ C.atIndex k i = w := by
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨k,hk,eq⟩ := visited L C hx i C.len (Nat.le_refl _) (C.greatest x hx i)
    exact ⟨k,hk,eq.symm.trans e⟩
  · rintro ⟨k,hk,e⟩
    exact ⟨C.atIndex k,C.member k hk,e⟩

/-- Events of one step may split into several cycles. Record their times
and participants. These hypotheses require exactly the changed men to
participate, without imposing any other condition on the event set. -/
structure Events (C : Chain P) (E : Type) where
  time : E → Nat
  participates : E → Fin n → Prop
  time_ok : ∀ e, time e < C.len
  sound : ∀ e i, participates e i → Changed C (time e) i
  complete : ∀ k, k < C.len → ∀ i, Changed C k i →
    ∃ e, time e = k ∧ participates e i

variable {C : Chain P} {E : Type}

inductive Precedes (D : Events C E) : E → E → Prop
  | refl (e : E) : Precedes D e e
  | shared (e f : E) (i : Fin n) : D.time e < D.time f →
      D.participates e i → D.participates f i → Precedes D e f
  | trans (e f g : E) : Precedes D e f → Precedes D f g → Precedes D e g

def Ideal (D : Events C E) (S : E → Prop) : Prop :=
  ∀ e f, Precedes D e f → S f → S e

def image (D : Events C E) (x : Matching n) (e : E) : Prop :=
  Selected C x (D.time e)

theorem image_ideal (L : LatticeLaws P) (D : Events C E) {x : Matching n}
    (hx : Stable P x) : Ideal D (image D x) := by
  intro e f h
  induction h with
  | refl => exact fun a => a
  | shared e f i before a b =>
    intro sel
    have ge := (selected_iff L C hx (D.time_ok f) (D.sound f i b)).mp sel
    have h := C.ordered (D.time e + 1) (D.time f + 1) (by omega) (D.time_ok f) i
    exact ⟨i,D.sound e i a,Nat.le_trans h ge⟩
  | trans _ _ _ _ _ ih1 ih2 => exact fun a => ih1 (ih2 a)

theorem image_order (L : LatticeLaws P) (D : Events C E) {x y : Matching n}
    (hx : Stable P x) (hy : Stable P y) :
    (∀ e, image D x e → image D y e) ↔ Below P x y := by
  constructor
  · intro sub i
    have aux (j : Nat) (hj : j ≤ C.len) (h : rank P (C.atIndex j) i ≤ rank P x i) :
        rank P (C.atIndex j) i ≤ rank P y i := by
      induction j with
      | zero => exact C.least y hy i
      | succ j ih =>
        have inc := C.ordered j (j+1) (by omega) hj i
        rcases Nat.lt_or_ge (rank P (C.atIndex j) i) (rank P (C.atIndex (j+1)) i)
          with change | eq
        · obtain ⟨e,t,he⟩ := D.complete j hj i change
          have take : image D x e := by
            unfold image
            rw [t]
            exact ⟨i,change,h⟩
          have ge := (selected_iff L C hy (D.time_ok e) (D.sound e i he)).mp (sub e take)
          rw [t] at ge
          exact ge
        · exact Nat.le_trans eq (ih (by omega) (Nat.le_trans inc h))
    obtain ⟨k,hk,eq⟩ := visited L C hx i C.len (Nat.le_refl _) (C.greatest x hx i)
    have h : rank P x i = rank P (C.atIndex k) i := congrArg (P.men i) eq
    exact Nat.le_trans (Nat.le_of_eq h) (aux k hk (Nat.le_of_eq h.symm))
  · intro h e
    rintro ⟨i,change,t⟩
    exact ⟨i,change,Nat.le_trans t (h i)⟩

theorem image_injective (L : LatticeLaws P) (D : Events C E) {x y : Matching n}
    (hx : Stable P x) (hy : Stable P y)
    (same : ∀ e, image D x e ↔ image D y e) : x = y := by
  have a := (image_order L D hx hy).mp (fun e => (same e).mp)
  have b := (image_order L D hy hx).mp (fun e => (same e).mpr)
  exact funext fun i => P.strictM i _ _ (Nat.le_antisymm (a i) (b i))

def embedding (L : LatticeLaws P) (D : Events C E)
    (x : {x : Matching n // Stable P x}) : {S : E → Prop // Ideal D S} :=
  ⟨image D x.val,image_ideal L D x.property⟩

theorem embedding_injective (L : LatticeLaws P) (D : Events C E)
    (x y : {x : Matching n // Stable P x}) (same : embedding L D x = embedding L D y) :
    x = y := by
  apply Subtype.ext
  apply image_injective L D x.property y.property
  intro e
  exact Iff.of_eq (congrArg (fun t => t.val e) same)


/-- Every nontrivial relation strictly increases event time. -/
theorem time_strict {D : Events C E} {e f : E} (h : Precedes D e f) :
    e = f ∨ D.time e < D.time f := by
  induction h with
  | refl => exact Or.inl rfl
  | shared _ _ _ h _ _ => exact Or.inr h
  | trans e f g _ _ ih1 ih2 =>
    rcases ih1 with rfl | lt
    · exact ih2
    · rcases ih2 with rfl | gt
      · exact Or.inr lt
      · exact Or.inr (Nat.lt_trans lt gt)

theorem antisymmetric {D : Events C E} {e f : E}
    (a : Precedes D e f) (b : Precedes D f e) : e = f := by
  rcases time_strict a with rfl | lt
  · rfl
  rcases time_strict b with eq | gt
  · exact eq.symm
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt lt) gt)

/-- Remove the image of the last element and shift higher values down. -/
private theorem fin_bound {a b : Nat} (f : Fin a → Fin b)
    (hf : ∀ i j, f i = f j → i = j) : a ≤ b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => exact Fin.elim0 (f (Fin.last a))
    | succ b =>
      let top := (f (Fin.last a)).val
      let x (i : Fin a) := (f i.castSucc).val
      have diff (i : Fin a) : x i ≠ top := by
        intro h
        have t := hf i.castSucc (Fin.last a) (Fin.ext h)
        have q := congrArg Fin.val t
        change i.val = a at q
        omega
      have bound (i : Fin a) : x i < b+1 := (f i.castSucc).isLt
      let g : Fin a → Fin b := fun i =>
        ⟨if x i < top then x i else x i - 1, by
          have h := diff i
          have h' := bound i
          have h'' : top < b+1 := (f (Fin.last a)).isLt
          split <;> omega⟩
      have inj (i j : Fin a) (e : g i = g j) : i = j := by
        have h := congrArg Fin.val e
        change (if x i < top then x i else x i - 1) =
               (if x j < top then x j else x j - 1) at h
        have d := diff i
        have d' := diff j
        have eq : x i = x j := by split at h <;> split at h <;> omega
        have q := hf i.castSucc j.castSucc (Fin.ext eq)
        have v := congrArg Fin.val q
        exact Fin.ext v
      exact Nat.succ_le_succ (ih g inj)

/-- A code for the ideals using b possible values bounds every family
of distinct stable matchings by b. No enumeration convention is assumed. -/
theorem count_le (L : LatticeLaws P) (D : Events C E) {a b : Nat}
    (family : Fin a → Matching n) (ok : ∀ i, Stable P (family i))
    (distinct : ∀ i j, family i = family j → i = j)
    (code : {S : E → Prop // Ideal D S} → Fin b)
    (unique : ∀ s t, code s = code t → s = t) :
    a ≤ b := by
  let elem (i : Fin a) : {x : Matching n // Stable P x} := ⟨family i,ok i⟩
  apply fin_bound (fun i => code (embedding L D (elem i)))
  intro i j eq
  have e := embedding_injective L D (elem i) (elem j) (unique _ _ eq)
  exact distinct i j (congrArg Subtype.val e)

#print axioms stable_pair_iff
#print axioms image_order
#print axioms embedding_injective
#print axioms antisymmetric
#print axioms count_le

end MarriageChain
