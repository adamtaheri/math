import Graph

/- A direct certificate of connectivity after up to four vertex deletions.
   A small deletion predicate can list all its members in at most four places.
   The list may contain repetitions or additional vertices. -/
namespace Graph

def Small (D : Nat → Prop) : Prop :=
  ∃ deleted : List Nat, deleted.length ≤ 4 ∧ ∀ v, D v → v ∈ deleted

/-- Reflexive symmetric transitive closure on surviving graph vertices. -/
inductive Joined (D : Nat → Prop) : Nat → Nat → Prop where
  | stay {u : Nat} : u < 267 → ¬ D u → Joined D u u
  | link {u v : Nat} : u < 267 → v < 267 → ¬ D u → ¬ D v → adj u v = true → Joined D u v
  | rev {u v : Nat} : Joined D u v → Joined D v u
  | glue {u v w : Nat} : Joined D u v → Joined D v w → Joined D u w

/-- All surviving labels below k are joined. The intermediate vertices may
    use the entire surviving graph. -/
def Together (D : Nat → Prop) (k : Nat) : Prop :=
  ∀ u, u < k → ¬ D u → ∀ v, v < k → ¬ D v → Joined D u v

abbrev Fan := List (List Nat)
abbrev Layer := List Fan

/-- Pairwise disjointness of the displayed vertex lists. -/
def separate : Fan → Bool
  | [] => true
  | p :: ps => (p.all fun x => ps.all fun q => !q.contains x) && separate ps

/-- A list of fewer deleted vertices than disjoint routes misses a route. -/
theorem untouched {ps : Fan} (hs : separate ps = true) (d : List Nat)
    (hlt : d.length < ps.length) :
    ∃ p ∈ ps, ∀ x ∈ p, x ∉ d := by
  induction ps generalizing d with
  | nil => simp at hlt
  | cons p ps ih =>
    rw [separate, Bool.and_eq_true] at hs
    by_cases h : ∃ x ∈ p, x ∈ d
    · obtain ⟨x, xp, xd⟩ := h
      have pos := List.length_pos_of_mem xd
      rw [List.length_cons] at hlt
      have lt : (d.erase x).length < ps.length := by
        rw [List.length_erase_of_mem xd]
        omega
      obtain ⟨q, hq, hit⟩ := ih hs.2 (d.erase x) lt
      refine ⟨q, List.mem_cons_of_mem _ hq, ?_⟩
      intro z hz zd
      have sep := List.all_eq_true.mp (List.all_eq_true.mp hs.1 x xp) q hq
      have ne : z ≠ x := by
        intro he
        subst z
        simp [hz] at sep
      exact hit z hz ((List.mem_erase_of_ne ne).mpr zd)
    · exact ⟨p, List.mem_cons_self, fun x hx hxd => h ⟨x,hx,hxd⟩⟩

/-- If t is specified the last edge to t is implicit. Otherwise the last
    vertex must be strictly below the source i and is included in the list. -/
def route (i : Nat) (t : Option Nat) (u : Nat) : List Nat → Bool
  | [] => match t with
          | some y => adj u y
          | none => decide (u < i)
  | v :: p => adj u v && decide (v < 267) && route i t v p

def accepts (i : Nat) (t : Option Nat) (ps : Fan) : Bool :=
  decide (4 < ps.length) && separate ps && ps.all (route i t i)

def GoalAt (D : Nat → Prop) (i : Nat) (t : Option Nat) (u : Nat) : Prop :=
  match t with
  | some y => Joined D u y
  | none => ∃ z, z < i ∧ ¬ D z ∧ Joined D u z

def TargetOk (D : Nat → Prop) (t : Option Nat) : Prop :=
  match t with
  | some y => y < 267 ∧ ¬ D y
  | none => True

theorem route_sound {D : Nat → Prop} {i u : Nat} {t : Option Nat} {p : List Nat}
    (ht : TargetOk D t) (hu : u < 267) (su : ¬ D u)
    (hp : route i t u p = true) (safe : ∀ x ∈ p, ¬ D x) : GoalAt D i t u := by
  induction p generalizing u with
  | nil =>
    cases t with
    | none =>
      have h : u < i := by simpa [route] using hp
      exact ⟨u, h, su, .stay hu su⟩
    | some y =>
      change y < 267 ∧ ¬ D y at ht
      exact Joined.link hu ht.1 su ht.2 (by simpa [route] using hp)
  | cons v p ih =>
    simp only [route, Bool.and_eq_true, decide_eq_true_eq] at hp
    have sv := safe v List.mem_cons_self
    have edge := Joined.link hu hp.1.2 su sv hp.1.1
    have tail := ih hp.1.2 sv hp.2 (fun x hx => safe x (List.mem_cons_of_mem _ hx))
    cases t with
    | none =>
      obtain ⟨z, hz, sz, reach⟩ := tail
      exact ⟨z,hz,sz,.glue edge reach⟩
    | some y => exact Joined.glue edge tail

theorem accepts_sound {D : Nat → Prop} {i : Nat} {t : Option Nat} {ps : Fan}
    (hd : Small D) (ht : TargetOk D t) (hi : i < 267) (si : ¬ D i)
    (h : accepts i t ps = true) : GoalAt D i t i := by
  obtain ⟨d, hlen, mem⟩ := hd
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, safe⟩ := untouched h.1.2 d (Nat.lt_of_le_of_lt hlen h.1.1)
  exact route_sound ht hi si (List.all_eq_true.mp h.2 p hp)
    (fun x hx bad => safe x hx (mem x bad))

/-- Direct checks for all smaller labels, listed in decreasing order. -/
def allTargets (i : Nat) : Layer → Bool
  | [] => true
  | ps :: rest => accepts i (some rest.length) ps && allTargets i rest

theorem allTargets_sound {i : Nat} {fs : Layer} (h : allTargets i fs = true)
    (y : Nat) (hy : y < fs.length) : ∃ ps, accepts i (some y) ps = true := by
  induction fs with
  | nil => simp at hy
  | cons ps fs ih =>
    rw [allTargets, Bool.and_eq_true] at h
    rw [List.length_cons] at hy
    by_cases e : y = fs.length
    · exact ⟨ps, e.symm ▸ h.1⟩
    · exact ih h.2 (by omega)

def layerOk (i : Nat) (fs : Layer) : Bool :=
  if i < 5 then decide (i = fs.length) && allTargets i fs
  else match fs with
       | [ps] => accepts i none ps
       | _ => false

theorem grow {D : Nat → Prop} {i : Nat} {fs : Layer}
    (hd : Small D) (hi : i < 267) (before : Together D i)
    (h : layerOk i fs = true) : Together D (i+1) := by
  have next : ¬ D i → ∀ y, y < i → ¬ D y → Joined D i y := by
    intro si y hy sy
    unfold layerOk at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ps, good⟩ := allTargets_sound h.2 y (h.1 ▸ hy)
      exact accepts_sound hd (show TargetOk D (some y) from ⟨Nat.lt_trans hy hi, sy⟩) hi si good
    · obtain ⟨ps, good⟩ : ∃ ps, accepts i none ps = true := by
        split at h
        · exact ⟨_,h⟩
        · contradiction
      have reached := accepts_sound hd (show TargetOk D none from trivial) hi si good
      obtain ⟨z,hz,sz,path⟩ := reached
      exact .glue path (before z hz sz y hy sy)
  intro u hu su v hv sv
  by_cases eu : u = i
  · subst u
    by_cases ev : v = i
    · subst v
      exact .stay hi su
    · exact next su v (by omega) sv
  · by_cases ev : v = i
    · subst v
      exact .rev (next sv u (by omega) su)
    · exact before u (by omega) su v (by omega) sv

def verify (i : Nat) : List Layer → Bool
  | [] => true
  | fs :: rest => layerOk i fs && verify (i+1) rest

theorem verify_sound {D : Nat → Prop} {i : Nat} {rows : List Layer}
    (hd : Small D) (bound : i + rows.length ≤ 267) (start : Together D i)
    (good : verify i rows = true) : Together D (i + rows.length) := by
  induction rows generalizing i with
  | nil => exact start
  | cons fs rest ih =>
    rw [verify, Bool.and_eq_true] at good
    rw [List.length_cons] at bound ⊢
    rw [show i + (rest.length + 1) = i + 1 + rest.length from by omega]
    exact ih (by omega) (grow hd (by omega) start good.1) good.2

end Graph
